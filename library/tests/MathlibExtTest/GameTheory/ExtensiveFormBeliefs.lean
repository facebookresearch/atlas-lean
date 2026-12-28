/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormBeliefs
public import MathlibExtTest.GameTheory.SignalingBeliefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Beliefs from actual reach probabilities in extensive-form trees

A fixture tree recreates the prior, the sender's behavior law and the receiver's information
cells of the week's signaling game as an `ExtensiveFormGame`: chance draws the type, the sender
moves at the information set labeled by its type, and the receiver moves at the information set
labeled by the message. It is not that game: the receiver has three dummy actions and every
terminal payoff is zero, so no game or incentive equivalence is claimed. The reach probability
of each receiver occurrence, computed from the actual terminal-history law, is the prior times
the sender's behavior probability, so for every message the tree's posterior weights on the
occurrences of the receiver's cell are the signaling-game posterior weights: `3/5` on the high
type after `a`. These weights form a belief only where the message has positive weight; the cell
after `z` has zero reach and its posterior weights are all zero. A second tree, with one cell
repeated along a single path, shows that without the no-absentmindedness hypothesis the reach
probabilities of a cell's occurrences can add up to more than `1`, so that the cell's reach
weight differs from the probability of entering it.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.ExtensiveFormBeliefs

open MathlibExt.GameTheory MathlibExt.Probability.Statistics.Bayesian ExtensiveFormGame
open MathlibExtTest.GameTheory.SignalingBeliefs

/-- Information-set labels: types for the sender (player `0`, label `2` unused), messages for
the receiver (player `1`). -/
abbrev Info : Fin 2 → Type := fun _ => Fin 3

/-- Actions: messages for the sender, and three receiver actions (only the information set
matters for beliefs). -/
abbrev Act : (i : Fin 2) → Info i → Type := fun _ _ => Fin 3

/-- A probability mass function on `Fin n` from nonnegative real weights summing to `1`. -/
noncomputable def lawOf {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    PMF (Fin n) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, hs, ENNReal.ofReal_one])

theorem lawOf_apply {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (i : Fin n) : lawOf w hw hs i = ENNReal.ofReal (w i) :=
  PMF.ofFintype_apply _ _

/-- The chance law of the type. -/
noncomputable def typeLaw : PMF (Fin 2) := lawOf game.prior game.prior_nonneg game.sum_prior

/-- The sender's local law at the information set of each type. -/
noncomputable def senderLaw : Fin 3 → PMF (Fin 3) :=
  Fin.lastCases (PMF.pure 0) fun t =>
    lawOf (sigma t) (sigma_isSenderStrategy t).1 (sigma_isSenderStrategy t).2

/-- The behavior profile: the sender follows `sigma`; the receiver's choice is irrelevant. -/
noncomputable def profile : ∀ i, BehaviorStrategy Act i :=
  fun i h => if i = 0 then senderLaw h else PMF.pure 0

/-- The fixture tree: the signaling game's prior, sender law and receiver cells, with three dummy
receiver actions and zero terminal payoffs. -/
noncomputable def tree : ExtensiveFormGame (Fin 2) Info Act :=
  .chance typeLaw fun t => .decision 0 t.castSucc fun m => .decision 1 m fun _ => .terminal 0

/-- The receiver's occurrence after type `t` sends message `m`. -/
def recvOcc (t : Fin 2) (m : Fin 3) : tree.Occurrence :=
  Option.some (Sigma.mk t (Option.some (Sigma.mk m Option.none)))

theorem occurrenceReach_recvOcc (t : Fin 2) (m : Fin 3) :
    tree.occurrenceReach profile (recvOcc t m) = ENNReal.ofReal (game.prior t) *
      (ENNReal.ofReal (sigma t m) * 1) := by
  unfold recvOcc tree
  erw [occurrenceReach_chance_some, occurrenceReach_decision_some, occurrenceReach_root]
  simp [typeLaw, lawOf_apply, profile, senderLaw]

theorem occurrenceReachReal_recvOcc (t : Fin 2) (m : Fin 3) :
    tree.occurrenceReachReal profile (recvOcc t m) = game.reach sigma (t, m) := by
  rw [occurrenceReachReal, occurrenceReach_recvOcc, mul_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (game.prior_nonneg t),
    ENNReal.toReal_ofReal ((sigma_isSenderStrategy t).1 m)]
  rfl

theorem recvOcc_injective (m : Fin 3) : Function.Injective fun t => recvOcc t m := by
  intro t t' h
  exact (Sigma.mk.inj (Option.some.inj h)).1

/-- The occurrences of the receiver's cell after `m` are exactly the histories `(t, m)`. -/
theorem inCell_recv_iff (m : Fin 3) (o : tree.Occurrence) :
    tree.InCell ⟨1, m⟩ o ↔ ∃ t, o = recvOcc t m := by
  constructor
  · intro h
    rcases o with _ | ⟨t, _ | ⟨m', _ | ⟨r, u⟩⟩⟩
    · simp [InCell, subtreeAt, rootLabel, tree] at h
    · simp [InCell, subtreeAt, rootLabel, tree] at h
    · have hm : m' = m := by simpa [InCell, subtreeAt, rootLabel, tree] using h
      subst hm
      exact ⟨t, rfl⟩
    · simp [InCell, subtreeAt, rootLabel, tree] at h
  · rintro ⟨t, rfl⟩
    rfl

theorem cellOccurrences_recv (m : Fin 3) :
    tree.cellOccurrences ⟨1, m⟩ = Finset.univ.map ⟨fun t => recvOcc t m, recvOcc_injective m⟩ := by
  ext o
  rw [mem_cellOccurrences, inCell_recv_iff, Finset.mem_map]
  exact ⟨fun ⟨t, h⟩ => ⟨t, Finset.mem_univ _, h.symm⟩, fun ⟨t, _, h⟩ => ⟨t, h.symm⟩⟩

/-- The reach weight of the receiver's cell after `m`, computed from the tree's terminal-history
law, is the signaling game's reach probability of that information set. -/
theorem cellReach_recv (m : Fin 3) :
    tree.cellReach profile ⟨1, m⟩ = game.cellReach sigma m := by
  rw [ExtensiveFormGame.cellReach_eq_sum, cellOccurrences_recv,
    Finset.sum_map, SignalingGame.cellReach_eq_finiteEvidence]
  exact Finset.sum_congr rfl fun t _ => occurrenceReachReal_recvOcc t m

/-- **Bridge**: for every message `m`, the tree's posterior weights on the occurrences of the
receiver's cell are the signaling-game posterior weights over types. They form a belief only when
`m` has positive weight. -/
theorem cellPosterior_recv (t : Fin 2) (m : Fin 3) :
    tree.cellPosterior profile ⟨1, m⟩ (recvOcc t m) =
      finitePosterior game.prior (fun t => sigma t m) t := by
  have hin : tree.InCell ⟨1, m⟩ (recvOcc t m) := (inCell_recv_iff m _).2 ⟨t, rfl⟩
  have h := cellReach_recv m
  unfold ExtensiveFormGame.cellReach at h
  have hind : tree.cellIndicator ⟨1, m⟩ (recvOcc t m) = 1 := by simp [cellIndicator, hin]
  unfold cellPosterior finitePosterior
  rw [h, hind, mul_one, occurrenceReachReal_recvOcc, SignalingGame.cellReach_eq_finiteEvidence]
  rfl

/-- The exercise in the tree: after `a` the receiver's occurrence following `high` has belief
`3/5`. -/
theorem cellPosterior_high_a : tree.cellPosterior profile ⟨1, 0⟩ (recvOcc 0 0) = 3 / 5 := by
  rw [cellPosterior_recv, finitePosterior_a]
  simp

theorem isBeliefAt_recv_a : tree.IsBeliefAt ⟨1, 0⟩ (tree.cellPosterior profile ⟨1, 0⟩) :=
  isBeliefAt_cellPosterior profile tree (by rw [cellReach_recv, cellReach_a]; norm_num)

/-- At the reached cell after `a`, every consistent belief is the tree's Bayes update. -/
theorem eq_cellPosterior_recv_a (μ : tree.Occurrence → ℝ) (hμ : tree.IsBeliefAt ⟨1, 0⟩ μ)
    (h : tree.IsBayesConsistentAt profile ⟨1, 0⟩ μ) : μ = tree.cellPosterior profile ⟨1, 0⟩ :=
  eq_cellPosterior profile tree (by rw [cellReach_recv, cellReach_a]; norm_num) hμ h

/-- No two receiver occurrences of one cell lie on a common path. -/
theorem noAbsentmindedness_recv (m : Fin 3) : tree.NoAbsentmindedness ⟨1, m⟩ := by
  intro o o' ho ho' hb
  obtain ⟨t, rfl⟩ := (inCell_recv_iff m o).1 ho
  obtain ⟨t', rfl⟩ := (inCell_recv_iff m o').1 ho'
  obtain rfl : t = t' := eq_of_isBelow_chance_some_some hb
  rfl

/-- Play enters the receiver's cell after `a` with probability `5/12`. -/
theorem enterProb_recv_a : (tree.enterProb profile ⟨1, 0⟩).toReal = 5 / 12 := by
  rw [← cellReach_eq_toReal_enterProb profile tree (noAbsentmindedness_recv 0), cellReach_recv,
    cellReach_a]

/-- The impossible signal `z`: its cell in the tree has zero reach. -/
theorem cellReach_recv_z : tree.cellReach profile ⟨1, 2⟩ = 0 := by
  rw [cellReach_recv, cellReach_z]

theorem not_isBeliefAt_recv_z : ¬ tree.IsBeliefAt ⟨1, 2⟩ (tree.cellPosterior profile ⟨1, 2⟩) :=
  not_isBeliefAt_cellPosterior_of_cellReach_eq_zero profile tree cellReach_recv_z

theorem isBayesConsistentAt_recv_z (μ : tree.Occurrence → ℝ) :
    tree.IsBayesConsistentAt profile ⟨1, 2⟩ μ :=
  isBayesConsistentAt_of_cellReach_eq_zero profile tree cellReach_recv_z μ

/-- Normalization where the cell is reached: after `a` the posterior weights sum to `1`. -/
theorem sum_cellPosterior_recv_a : ∑ o, tree.cellPosterior profile ⟨1, 0⟩ o = 1 :=
  isBeliefAt_recv_a.2.2

/-- After `z`, whose cell has zero reach, every posterior weight is zero. -/
theorem cellPosterior_recv_z : tree.cellPosterior profile ⟨1, 2⟩ = fun _ => 0 := by
  funext o
  exact finitePosterior_eq_zero_of_finiteEvidence_eq_zero cellReach_recv_z o

/-- No normalization where the cell is not reached: after `z` the posterior weights do not sum
to `1`. -/
theorem sum_cellPosterior_recv_z_ne_one : ∑ o, tree.cellPosterior profile ⟨1, 2⟩ o ≠ 1 := by
  rw [cellPosterior_recv_z]
  simp

/-! ### Boundary: a cell repeated along one path -/

/-- A tree whose only information cell is visited twice along the same path. -/
noncomputable def driver : ExtensiveFormGame (Fin 2) Info Act :=
  .decision 0 0 fun _ => .decision 0 0 fun _ => .terminal 0

/-- Always take action `0`. -/
noncomputable def driverProfile : ∀ i, BehaviorStrategy Act i := fun _ _ => PMF.pure 0

/-- The second visit to the cell. -/
def second : driver.Occurrence := Option.some (Sigma.mk 0 Option.none)

theorem inCell_driver_root : driver.InCell ⟨0, 0⟩ driver.root := rfl

theorem inCell_second : driver.InCell ⟨0, 0⟩ second := rfl

theorem root_ne_second : driver.root ≠ second := fun h => Option.some_ne_none _ h.symm

theorem not_noAbsentmindedness_driver : ¬ driver.NoAbsentmindedness ⟨0, 0⟩ :=
  fun h => root_ne_second (h _ _ inCell_driver_root inCell_second (driver.isBelow_root _))

theorem occurrenceReach_second : driver.occurrenceReach driverProfile second = 1 := by
  unfold second driver
  erw [occurrenceReach_decision_some, occurrenceReach_root]
  simp [driverProfile]

open scoped Classical in
/-- Both visits are occurrences of the repeated cell. -/
theorem pair_subset_cellOccurrences_driver :
    ({driver.root, second} : Finset driver.Occurrence) ⊆ driver.cellOccurrences ⟨0, 0⟩ := by
  intro o ho
  simp only [Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl
  · exact mem_cellOccurrences.2 inCell_driver_root
  · exact mem_cellOccurrences.2 inCell_second

/-- Without no-absentmindedness the reach probabilities of a cell's occurrences can add up to
more than `1`: node masses need not form a probability distribution. -/
theorem one_lt_sum_occurrenceReach_driver :
    1 < ∑ o ∈ driver.cellOccurrences ⟨0, 0⟩, driver.occurrenceReach driverProfile o := by
  classical
  have h2 := Finset.sum_le_sum_of_subset (f := fun o => driver.occurrenceReach driverProfile o)
    pair_subset_cellOccurrences_driver
  rw [Finset.sum_pair root_ne_second, occurrenceReach_root, occurrenceReach_second,
    one_add_one_eq_two] at h2
  exact lt_of_lt_of_le ENNReal.one_lt_two h2

theorem sum_occurrenceReach_driver_ne_enterProb :
    ∑ o ∈ driver.cellOccurrences ⟨0, 0⟩, driver.occurrenceReach driverProfile o ≠
      driver.enterProb driverProfile ⟨0, 0⟩ :=
  fun h => absurd (h ▸ enterProb_le_one driverProfile driver ⟨0, 0⟩)
    (not_le.2 one_lt_sum_occurrenceReach_driver)

/-- Play enters the repeated cell with probability `1`: it starts there. -/
theorem enterProb_driver : driver.enterProb driverProfile ⟨0, 0⟩ = 1 := by
  rw [enterProb, PMF.toOuterMeasure_apply_eq_one_iff]
  intro l _
  exact ⟨driver.root, inCell_driver_root, driver.isBelow_root _⟩

/-- The reach weight of the repeated cell is at least `2`: both visits have reach `1`. -/
theorem two_le_cellReach_driver : 2 ≤ driver.cellReach driverProfile ⟨0, 0⟩ := by
  classical
  rw [cellReach_eq_sum]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := driver.occurrenceReachReal driverProfile)
    pair_subset_cellOccurrences_driver fun _ _ _ => ENNReal.toReal_nonneg
  rw [Finset.sum_pair root_ne_second] at h2
  have hr : driver.occurrenceReachReal driverProfile driver.root = 1 := by
    simp [occurrenceReachReal, occurrenceReach_root]
  have hs : driver.occurrenceReachReal driverProfile second = 1 := by
    simp [occurrenceReachReal, occurrenceReach_second]
  linarith

/-- With repeated visits the reach weight of a cell differs from the probability of entering it:
here `cellReach ≥ 2` while `enterProb = 1`. -/
theorem cellReach_driver_ne_enterProb :
    driver.cellReach driverProfile ⟨0, 0⟩ ≠ (driver.enterProb driverProfile ⟨0, 0⟩).toReal := by
  rw [enterProb_driver, ENNReal.toReal_one]
  linarith [two_le_cellReach_driver]

end MathlibExtTest.GameTheory.ExtensiveFormBeliefs
