/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.TimeDelayBoolean.Estimation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Tauto

/-!
# Identifying time-delay Boolean relations

The two input indices are distinct and sorted for tabulation. Each hypothesis specifies a
pair, a target, and the unique triple excluded by the signed prerequisite. Compatibility
requires a common next profile at every input, not just agreement on the sample.

## References

* T.-H. Chueh, H. H.-S. Lu, *Inference of biological pathway from gene expression profiles
  by time delay boolean networks*, PLoS ONE 7(8) (2012) e42095, Boolean Network, The Structure
  of Time Delay Boolean Network, Identification Algorithm and Identification Algorithm with
  Noisy Array, Equations (1)–(5) and Tables 1–5, <https://doi.org/10.1371/journal.pone.0042095>,
  PMCID PMC3432056 (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.TimeDelayBoolean

open BooleanCube Finset

variable {n N : ℕ}

/-- The classical synchronous update. Each target reads its own list of input genes and
applies its Boolean function to their current values. -/
def nextProfile (k : Fin n → ℕ) (inputs : ∀ i, Fin (k i) → Fin n)
    (gate : ∀ i, BoolCube (k i) → Bool) (x : BoolCube n) : BoolCube n :=
  fun i => gate i (x ∘ inputs i)

/-- For the next bit `z` to have value `sign`, the current input function `g` must be on.
The two signs correspond to prerequisites for the target and its complement. -/
def prerequisite (sign g z : Bool) : Prop := z = sign → g = true

/-- Similarity requires that the next bit copy the current input function. -/
def similarity (g z : Bool) : Prop := z = g

/-- A false prerequisite excludes the specified output. A true prerequisite allows both
outputs, so the next state need not be unique. -/
theorem prerequisite_outputs (s z : Bool) :
    (prerequisite s false z ↔ z ≠ s) ∧ prerequisite s true false ∧ prerequisite s true true := by
  simp [prerequisite]

/-- Prerequisites for the two opposite target values reduce to similarity when their
input functions are complementary. -/
theorem complementary_iff (g z : Bool) :
    prerequisite true g z ∧ prerequisite false (!g) z ↔ similarity g z := by
  cases g <;> cases z <;> simp [prerequisite, similarity]

/-- Several prerequisites for one sign combine into a single conjunction. -/
theorem combine_iff {ι : Type*} (S : Finset ι) (g : ι → Bool) (s z : Bool) :
    prerequisite s (decide (∀ i ∈ S, g i = true)) z ↔ ∀ i ∈ S, prerequisite s (g i) z := by
  simp only [prerequisite, decide_eq_true_eq]
  exact ⟨fun h i hi hz => h hz i hi, fun h hz i hi => h i hi hz⟩

/-- For each input, the disjunct is the bit itself if the corresponding bit of `f` is
false and its negation otherwise. The third bit selects the required output polarity. -/
def basic (f x : Cell) : Prop :=
  prerequisite (f 2) ((x 0 != f 0) || (x 1 != f 1)) (x 2)

/-- A signed disjunction as prerequisite rules out precisely the cell indexing it. -/
theorem basic_iff (f x : Cell) : basic f x ↔ x ≠ f := by
  simp only [basic, prerequisite, Bool.or_eq_true, bne_iff_ne, ne_eq, funext_iff,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (x 2 = f 2 → ¬x 0 = f 0 ∨ ¬x 1 = f 1) ↔ ¬(x 0 = f 0 ∧ x 1 = f 1 ∧ x 2 = f 2)
  tauto

/-- The signed rules are distinct: if they agree on every sample then their forbidden
triples must agree. -/
theorem basic_injective : Function.Injective basic := by
  intro f g h
  by_contra hne
  have hfg := (basic_iff g f).mpr hne
  rw [← h, basic_iff] at hfg
  exact hfg rfl

/-- Noise-free identification: the relation holds throughout the sample exactly when its
forbidden triple has zero count. -/
theorem consistent_iff (y : Fin N → Cell) (f : Cell) :
    (∀ k, basic f (y k)) ↔ counts y f = 0 := by
  simp [basic_iff, counts, filter_eq_empty_iff]

/-- A target, an unordered pair of distinct inputs, and one of the eight signed clauses. -/
abbrev Hypothesis (n : ℕ) := Fin n × {s : Finset (Fin n) // s.card = 2} × Cell

/-- There are eight tests per target and unordered input pair. -/
theorem card_hypothesis (n : ℕ) : Fintype.card (Hypothesis n) = n * (n.choose 2 * 8) := by
  simp [Hypothesis, Fintype.card_finset_len, Cell, BoolCube]

/-- Take the two input bits from `x` at time `t` and the target bit from `z` at time `t+1`. -/
def triple (h : Hypothesis n) (x z : BoolCube n) : Cell :=
  let pair := h.2.1.val.orderEmbOfFin h.2.1.property
  ![x (pair 0), x (pair 1), z h.1]

/-- Scores are chosen separately for each hypothesis, allowing ties between maximizers. -/
def fits (data : Fin N → BoolCube n × BoolCube n) (score : Hypothesis n → ℝ) : Prop :=
  ∀ h, score h ∈ pScores (fun k => triple h (data k).1 (data k).2) h.2.2

/-- The retained relations are those whose score is strictly below `t`. Compatibility
means every input admits a next profile satisfying all of them simultaneously. -/
def compatible (score : Hypothesis n → ℝ) (t : ℝ) : Prop :=
  ∀ x, ∃ z, ∀ h, score h < t → basic h.2.2 (triple h x z)

/-- Reducing the threshold cannot introduce a conflict. -/
theorem compatible_mono {score : Hypothesis n → ℝ} {s t : ℝ} (hst : s ≤ t)
    (ht : compatible score t) : compatible score s := by
  intro x
  obtain ⟨z, hz⟩ := ht x
  exact ⟨z, fun h hh => hz h (hh.trans_le hst)⟩

/-- Every sample admits a family of constrained scores. For any such family there is a
largest conflict-free threshold in the probability range `[0,1]`. Ties at the threshold
are excluded, not split arbitrarily. -/
theorem maximum_compatibility (data : Fin N → BoolCube n × BoolCube n) :
    (∃ score, fits data score) ∧ ∀ score, fits data score →
      ∃ t, IsGreatest {t ∈ Set.Icc (0 : ℝ) 1 | compatible score t} t := by
  constructor
  · exact Classical.axiomOfChoice (fun h : Hypothesis n =>
      pScores_nonempty (fun k => triple h (data k).1 (data k).2) h.2.2)
  intro score hs
  have closed : IsClosed {t | compatible score t} := by
    unfold compatible
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    rw [Set.ofPred_exists]
    refine isClosed_iUnion_of_finite fun z => ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun h => ?_
    by_cases hb : basic h.2.2 (triple h x z)
    · simp [hb]
    · simp only [hb, imp_false, not_lt]
      exact isClosed_Iic
  apply (isCompact_Icc.inter_right closed).exists_isGreatest
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun x => ⟨x, ?_⟩⟩
  intro h hh
  obtain ⟨a, ha, he, _⟩ := hs h
  exact (hh.not_ge (he ▸ ha.1.1.1)).elim

end Domains.Biology.SystemsBiology.TimeDelayBoolean
