/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file adapt model definitions from openai/math at commit
3344da59991ed94f9ba711217b29c1d760badfa6:

`lean/ComparatorChallenges/MatroidProphet.lean`
`lean/ComparatorChallenges/MatroidSecretary.lean`

License for both files: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0).
File-history authors for both files: Anonymous. Neither file has a separate copyright notice.
-/
module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

/-!
# Irrevocable matroid prefix rules

A rule makes a jointly measurable Boolean decision at each rank from a seed, permitted side
information, and the ordered prefix of labelled weights through that rank. The accepted set
after `t` arrivals maps the successful ranks below `t` back to labels. Later arrivals do not
recompute any of these decisions. Feasibility requires independence on the allowed inputs
and a matroid with ground set all of `Fin n`. The offline comparator maximizes total weight
over the finite family of independent sets, including the empty set.

The same rule type models a separate sample from each label, a hidden weight vector with
seed-selected observations, and secretary selection after a seed-selected training prefix.
In the secretary experiment the reference permutation is independent of the seed and uniform;
the actual order must agree on the training prefix, with no restriction on its suffix.

## References

* *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*,
  Theorem 1.1 for the one-sample model, §2 (Proposition 2.1) for the hidden-vector model,
  and §7 (Corollary 7.1) for the uniform-prefix secretary model.
  [Pinned manuscript](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf)
* Pinned model definitions: [MatroidProphet.lean, lines 18–87](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatroidProphet.lean#L18-L87)
  and [MatroidSecretary.lean, lines 102–231](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatroidSecretary.lean#L102-L231).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MatroidPrefix

variable {n : ℕ}

/-- A real weight for each ground label. -/
abbrev Weights (n : ℕ) := Fin n → ℝ

/-- A finite bit-string seed. -/
abbrev BitSeed (bits : ℕ) := Fin bits → Bool

/-- An ordered bijection from arrival ranks to ground labels. -/
abbrev ArrivalOrder (n : ℕ) := Equiv.Perm (Fin n)

instance (n : ℕ) : MeasurableSpace (ArrivalOrder n) := ⊤

instance (n : ℕ) : MeasurableSingletonClass (ArrivalOrder n) := ⟨fun _ => trivial⟩

/-- The ordered labels and weights available when deciding at zero-based rank `k`. -/
abbrev Prefix (n : ℕ) (k : Fin n) := Fin (k.val + 1) → Fin n × ℝ

/-- Include a rank of the prefix at `k` into the full order. -/
def prefixIndex (k : Fin n) (j : Fin (k.val + 1)) : Fin n :=
  ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt k.isLt)⟩

/-- The current labelled weight is the last entry of the inclusive prefix. -/
def Prefix.current {k : Fin n} (p : Prefix n k) : Fin n × ℝ :=
  p (Fin.last k.val)

/-- Restrict the actual labelled weight sequence to the ranks through `k`. -/
def history (w : Weights n) (π : ArrivalOrder n) (k : Fin n) : Prefix n k :=
  fun j => (π (prefixIndex k j), w (π (prefixIndex k j)))

@[simp] theorem history_current (w : Weights n) (π : ArrivalOrder n) (k : Fin n) :
    Prefix.current (history w π k) = (π k, w (π k)) := by
  have h : prefixIndex k (Fin.last k.val) = k := Fin.ext rfl
  simp only [Prefix.current, history, h]

/-- A deterministic online decision given a seed and permitted side information. The side
information type is chosen by the experiment; the actual input is just the inclusive prefix. -/
structure PrefixRule (n : ℕ) (Seed Side : Type*) [MeasurableSpace Seed] [MeasurableSpace Side] where
  /-- The Boolean decision at an arrival. -/
  decide : (k : Fin n) → Seed → Side → Prefix n k → Bool
  /-- Joint measurability in all information supplied at an arrival. -/
  measurable_decide : ∀ k, Measurable
    (fun x : Seed × (Side × Prefix n k) => decide k x.1 x.2.1 x.2.2)

namespace PrefixRule

variable {Seed Side : Type*} [MeasurableSpace Seed] [MeasurableSpace Side]
variable (A : PrefixRule n Seed Side)

/-- Force rejection unless a jointly measurable predicate of the seed and prefix permits
selection. In particular, the restriction has no access to future arrivals. -/
def restrict (permit : (k : Fin n) → Seed → Prefix n k → Bool)
    (hmeas : ∀ k, Measurable (fun x : Seed × Prefix n k => permit k x.1 x.2)) :
    PrefixRule n Seed Side where
  decide k r s p := permit k r p && A.decide k r s p
  measurable_decide k := by
    have hproj : Measurable (fun x : Seed × (Side × Prefix n k) => (x.1, x.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact (measurable_of_countable (fun b : Bool × Bool => b.1 && b.2)).comp
      (((hmeas k).comp hproj).prodMk (A.measurable_decide k))

/-- Apply the rule to the actual prefix at rank `k`. -/
def decisionAt (r : Seed) (s : Side) (w : Weights n) (π : ArrivalOrder n) (k : Fin n) : Bool :=
  A.decide k r s (history w π k)

/-- Equal actual prefixes give the same decision with fixed seed and side information. -/
theorem decisionAt_congr (r : Seed) (s : Side) {w w' : Weights n} {π π' : ArrivalOrder n}
    {k : Fin n} (h : history w π k = history w' π' k) :
    A.decisionAt r s w π k = A.decisionAt r s w' π' k :=
  congrArg (A.decide k r s) h

/-- Keep the ranks below `t` whose own decision was to accept. -/
def acceptedRanks (r : Seed) (s : Side) (w : Weights n) (π : ArrivalOrder n) (t : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun k => k.val < t ∧ A.decisionAt r s w π k = true

@[simp] theorem mem_acceptedRanks (r : Seed) (s : Side) (w : Weights n) (π : ArrivalOrder n)
    (t : ℕ) (k : Fin n) :
    k ∈ A.acceptedRanks r s w π t ↔ k.val < t ∧ A.decisionAt r s w π k = true := by
  simp [acceptedRanks]

/-- The accepted labels after `t` arrivals (all arrivals if `n ≤ t`). -/
def acceptedThrough (r : Seed) (s : Side) (w : Weights n) (π : ArrivalOrder n) (t : ℕ) :
    Finset (Fin n) :=
  (A.acceptedRanks r s w π t).map π.toEmbedding

@[simp] theorem mem_acceptedThrough (r : Seed) (s : Side) (w : Weights n) (π : ArrivalOrder n)
    (t : ℕ) (e : Fin n) :
    e ∈ A.acceptedThrough r s w π t ↔
      (π.symm e).val < t ∧ A.decisionAt r s w π (π.symm e) = true := by
  rw [acceptedThrough, Finset.mem_map]
  change (∃ k ∈ A.acceptedRanks r s w π t, π k = e) ↔ _
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using (A.mem_acceptedRanks r s w π t k).mp hk
  · intro he
    exact ⟨π.symm e, (A.mem_acceptedRanks r s w π t (π.symm e)).mpr he, π.apply_symm_apply e⟩

@[simp] theorem acceptedThrough_zero (r : Seed) (s : Side) (w : Weights n) (π : ArrivalOrder n) :
    A.acceptedThrough r s w π 0 = ∅ := by
  ext e
  simp

/-- Acceptance is irrevocable: increasing the time only adds successful ranks. -/
theorem acceptedThrough_mono (r : Seed) (s : Side) (w : Weights n) (π : ArrivalOrder n) :
    Monotone (A.acceptedThrough r s w π) := by
  intro t u h e he
  simp only [mem_acceptedThrough] at he ⊢
  exact ⟨he.1.trans_le h, he.2⟩

/-- Agreement on the first `t` labelled weights suffices for agreement on the accepted set
at time `t`, even if both the order and weights subsequently differ. -/
theorem acceptedThrough_congr (r : Seed) (s : Side) {w w' : Weights n} {π π' : ArrivalOrder n}
    {t : ℕ} (h : ∀ k : Fin n, k.val < t → (π k, w (π k)) = (π' k, w' (π' k))) :
    A.acceptedThrough r s w π t = A.acceptedThrough r s w' π' t := by
  have hd (k : Fin n) (hk : k.val < t) :
      A.decisionAt r s w π k = A.decisionAt r s w' π' k := by
    apply A.decisionAt_congr r s
    funext j
    exact h (prefixIndex k j) ((Nat.lt_succ_iff.mp j.isLt).trans_lt hk)
  ext e
  simp only [acceptedThrough, Finset.mem_map, mem_acceptedRanks]
  change (∃ k : Fin n, (k.val < t ∧ A.decisionAt r s w π k = true) ∧ π k = e) ↔
    (∃ k : Fin n, (k.val < t ∧ A.decisionAt r s w' π' k = true) ∧ π' k = e)
  constructor
  · rintro ⟨k, ⟨hk, ha⟩, he⟩
    exact ⟨k, ⟨hk, (hd k hk).symm.trans ha⟩, (congrArg Prod.fst (h k hk)).symm.trans he⟩
  · rintro ⟨k, ⟨hk, ha⟩, he⟩
    exact ⟨k, ⟨hk, (hd k hk).trans ha⟩, (congrArg Prod.fst (h k hk)).trans he⟩

/-- Feasibility on a full-ground matroid for every seed, allowed side input, nonnegative
actual vector, arrival order and prefix length. -/
def Feasible (M : Matroid (Fin n)) (allowed : Side → Prop) : Prop :=
  M.E = Set.univ ∧
    ∀ r s w π t, allowed s → (∀ e, 0 ≤ w e) →
      M.Indep (A.acceptedThrough r s w π t : Set (Fin n))

end PrefixRule

noncomputable section

/-- Total weight of a set of labels. -/
def weight (w : Weights n) (I : Finset (Fin n)) : ℝ :=
  ∑ e ∈ I, w e

/-- Total actual weight selected through the end of the arrival order. -/
def PrefixRule.reward {Seed Side : Type*} [MeasurableSpace Seed] [MeasurableSpace Side]
    (A : PrefixRule n Seed Side) (r : Seed) (s : Side) (w : Weights n) (π : ArrivalOrder n) : ℝ :=
  weight w (A.acceptedThrough r s w π n)

/-- Enumerate the independent subsets of the finite label set. -/
noncomputable def independentSets (M : Matroid (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.powerset).filter fun I => M.Indep (I : Set (Fin n))

@[simp] theorem mem_independentSets {M : Matroid (Fin n)} {I : Finset (Fin n)} :
    I ∈ independentSets M ↔ M.Indep (I : Set (Fin n)) := by
  classical
  simp [independentSets]

theorem independentSets_nonempty (M : Matroid (Fin n)) : (independentSets M).Nonempty :=
  ⟨∅, mem_independentSets.mpr (by simp)⟩

/-- The exact finite maximum weight of an independent set. The empty set is independent,
so the maximum is nonnegative even for signed weights. -/
noncomputable def offlineOptimum (M : Matroid (Fin n)) (w : Weights n) : ℝ := by
  classical
  exact ((independentSets M).image (weight w)).max' ((independentSets_nonempty M).image _)

theorem weight_le_offlineOptimum {M : Matroid (Fin n)} {I : Finset (Fin n)}
    (w : Weights n) (hI : M.Indep (I : Set (Fin n))) : weight w I ≤ offlineOptimum M w := by
  classical
  unfold offlineOptimum
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨I, mem_independentSets.mpr hI, rfl⟩)

theorem exists_weight_eq_offlineOptimum (M : Matroid (Fin n)) (w : Weights n) :
    ∃ I : Finset (Fin n), M.Indep (I : Set (Fin n)) ∧ weight w I = offlineOptimum M w := by
  classical
  have h : offlineOptimum M w ∈ (independentSets M).image (weight w) :=
    Finset.max'_mem _ _
  obtain ⟨I, hI, hweight⟩ := Finset.mem_image.mp h
  exact ⟨I, mem_independentSets.mp hI, hweight⟩

/-- The reward of a feasible rule on an allowed input is bounded by the offline maximum. -/
theorem PrefixRule.reward_le_offlineOptimum {Seed Side : Type*}
    [MeasurableSpace Seed] [MeasurableSpace Side] {A : PrefixRule n Seed Side}
    {M : Matroid (Fin n)} {allowed : Side → Prop} (hA : A.Feasible M allowed)
    (r : Seed) {s : Side} {w : Weights n} (π : ArrivalOrder n)
    (hs : allowed s) (hw : ∀ e, 0 ≤ w e) : A.reward r s w π ≤ offlineOptimum M w :=
  weight_le_offlineOptimum w (hA.2 r s w π n hs hw)

/-- A one-sample rule has a separate sample indexed by ground label; the actual vector is
used only to form successive prefixes and compute the reward. -/
abbrev OneSampleRule (n bits : ℕ) := PrefixRule n (BitSeed bits) (Weights n)

/-- Feasibility for every pair of nonnegative sample and actual vectors, in any order. -/
abbrev OneSampleRule.Feasible {bits : ℕ} (A : OneSampleRule n bits) (M : Matroid (Fin n)) :=
  PrefixRule.Feasible A M (fun s => ∀ e, 0 ≤ s e)

/-- The seed selects observations before seeing the weight vector. The core gets the masked
vector and the actual prefix; observed labels are excluded from selection. -/
structure HiddenRule (n bits : ℕ) where
  /-- Labels whose weights the seed permits the core to see in advance. -/
  mask : BitSeed bits → Finset (Fin n)
  /-- The online rule supplied with the masked vector. -/
  core : OneSampleRule n bits

namespace HiddenRule

variable {bits : ℕ} (A : HiddenRule n bits)

/-- Retain the observed weights and replace every other entry by zero. -/
def observed (r : BitSeed bits) (w : Weights n) : Weights n :=
  fun e => if e ∈ A.mask r then w e else 0

theorem observed_of_mem (r : BitSeed bits) (w : Weights n) {e : Fin n} (he : e ∈ A.mask r) :
    A.observed r w e = w e := by
  simp [observed, he]

theorem observed_of_notMem (r : BitSeed bits) (w : Weights n) {e : Fin n}
    (he : e ∉ A.mask r) : A.observed r w e = 0 := by
  simp [observed, he]

/-- Changing any of the unobserved coordinates leaves the side information unchanged. -/
theorem observed_congr (r : BitSeed bits) {w w' : Weights n}
    (h : ∀ e ∈ A.mask r, w e = w' e) : A.observed r w = A.observed r w' := by
  funext e
  by_cases he : e ∈ A.mask r
  · simp [observed, he, h e he]
  · simp [observed, he]

/-- Force rejection whenever the current label belongs to the seed-selected mask. -/
def toPrefixRule : OneSampleRule n bits :=
  A.core.restrict (fun _ r p => decide ((Prefix.current p).1 ∉ A.mask r)) (by
    intro k
    have hlabel : Measurable (fun p : Prefix n k => (Prefix.current p).1) :=
      measurable_fst.comp (measurable_pi_apply (Fin.last k.val))
    exact (measurable_of_countable (fun x : BitSeed bits × Fin n => decide (x.2 ∉ A.mask x.1))).comp
      (measurable_fst.prodMk (hlabel.comp measurable_snd)))

/-- Run the restricted rule with only the observed vector as side information. -/
def acceptedThrough (r : BitSeed bits) (w : Weights n) (π : ArrivalOrder n) (t : ℕ) :
    Finset (Fin n) :=
  A.toPrefixRule.acceptedThrough r (A.observed r w) w π t

@[simp] theorem mem_acceptedThrough (r : BitSeed bits) (w : Weights n) (π : ArrivalOrder n)
    (t : ℕ) (e : Fin n) :
    e ∈ A.acceptedThrough r w π t ↔ (π.symm e).val < t ∧ e ∉ A.mask r ∧
      A.core.decisionAt r (A.observed r w) w π (π.symm e) = true := by
  simp [acceptedThrough, PrefixRule.decisionAt, toPrefixRule, PrefixRule.restrict]

/-- Total actual weight selected outside the mask. -/
def reward (r : BitSeed bits) (w : Weights n) (π : ArrivalOrder n) : ℝ :=
  weight w (A.acceptedThrough r w π n)

/-- Feasibility is required only with the side information actually supplied by the mask. -/
def Feasible (M : Matroid (Fin n)) : Prop :=
  M.E = Set.univ ∧ ∀ r w π t, (∀ e, 0 ≤ w e) →
    M.Indep (A.acceptedThrough r w π t : Set (Fin n))

end HiddenRule

/-- A secretary rule has a finite seed. It uses no external side information, and the seed
chooses how many initial arrivals to observe without selecting any of them. -/
structure SecretaryRule (n seeds : ℕ) where
  /-- Number of training arrivals, between zero and `n` inclusive. -/
  trainingLength : Fin seeds → Fin (n + 1)
  /-- The decision rule on the labelled actual prefix. -/
  core : PrefixRule n (Fin seeds) Unit

/-- The orders agree at each rank strictly below the given length. -/
def SamePrefix (t : ℕ) (σ π : ArrivalOrder n) : Prop :=
  ∀ k : Fin n, k.val < t → σ k = π k

/-- The uniform law on reference permutations of all labels, including the unique empty
permutation when `n = 0`. -/
noncomputable def uniformArrivalLaw (n : ℕ) : Measure (ArrivalOrder n) :=
  Measure.uniformOfFinset (Finset.univ : Finset (ArrivalOrder n))

instance (n : ℕ) : IsProbabilityMeasure (uniformArrivalLaw n) where
  measure_univ := by
    rw [uniformArrivalLaw, Measure.uniformOfFinset_apply]
    simp [Fintype.card_perm, ENNReal.div_self, Nat.factorial_ne_zero]

namespace SecretaryRule

variable {seeds : ℕ} (A : SecretaryRule n seeds)

/-- Force rejection at all ranks strictly below the seed's training length. -/
def toPrefixRule : PrefixRule n (Fin seeds) Unit :=
  A.core.restrict (fun k r _ => decide ((A.trainingLength r).val ≤ k.val)) (by
    intro k
    exact (measurable_of_countable
      (fun r : Fin seeds => decide ((A.trainingLength r).val ≤ k.val))).comp measurable_fst)

/-- Apply the training restriction and run the core with no external side information. -/
def acceptedThrough (r : Fin seeds) (w : Weights n) (π : ArrivalOrder n) (t : ℕ) :
    Finset (Fin n) :=
  A.toPrefixRule.acceptedThrough r () w π t

@[simp] theorem mem_acceptedThrough (r : Fin seeds) (w : Weights n) (π : ArrivalOrder n)
    (t : ℕ) (e : Fin n) :
    e ∈ A.acceptedThrough r w π t ↔ (π.symm e).val < t ∧
      (A.trainingLength r).val ≤ (π.symm e).val ∧
      A.core.decisionAt r () w π (π.symm e) = true := by
  simp [acceptedThrough, PrefixRule.decisionAt, toPrefixRule, PrefixRule.restrict]

/-- Total actual weight selected after the training prefix. -/
def reward (r : Fin seeds) (w : Weights n) (π : ArrivalOrder n) : ℝ :=
  A.toPrefixRule.reward r () w π

/-- Feasibility for all permitted inputs, not just almost surely in one experiment. -/
abbrev Feasible (M : Matroid (Fin n)) : Prop := A.toPrefixRule.Feasible M fun _ => True

/-- A measurable seed and an independent uniform reference order, with an actual order that
agrees with the reference almost surely during training. The actual order need not be
independent of either random input. Only the actual inclusive prefix reaches the rule. -/
structure Experiment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (seedLaw : PMF (Fin seeds)) (seed : Ω → Fin seeds) (reference actual : Ω → ArrivalOrder n) :
    Prop where
  /-- The seed is a measurable random input. -/
  measurable_seed : Measurable seed
  /-- The reference permutation is measurable. -/
  measurable_reference : Measurable reference
  /-- The actual permutation (including any adversarial suffix) is measurable. -/
  measurable_actual : Measurable actual
  /-- The seed has its prescribed law. -/
  seed_law : Measure.map seed μ = seedLaw.toMeasure
  /-- The reference has the uniform permutation law. -/
  reference_law : Measure.map reference μ = uniformArrivalLaw n
  /-- The reference and seed are independent. -/
  indep_seed_reference : IndepFun seed reference μ
  /-- The reference supplies the order of the training arrivals. -/
  agrees_ae : ∀ᵐ ω ∂μ, SamePrefix (A.trainingLength (seed ω)).val (reference ω) (actual ω)

end SecretaryRule

end

end MatroidPrefix
