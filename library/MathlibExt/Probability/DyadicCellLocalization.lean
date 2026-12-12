/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from openai/math at
3344da59991ed94f9ba711217b29c1d760badfa6:

* `lean/ComparatorChallenges/GaussianInformation.lean`, lines 11–94:
  the cube, chart, block experiment, finite histories and disclosures.
* `lean/ComparatorChallenges/GaussianFiniteEntropy.lean`, lines 10–31 and 105–117:
  the cell geometry, uniform reference and heavy and first-heavy predicates.

Licensed under the Apache License, Version 2.0 (see `lean/LICENSE` in openai/math).
Authors: OpenAI (project attribution in the pinned `lean/formalization.yaml`).
Pinned file-history author for both files: Anonymous.
No specific copyright holder is named in the cited files or applicable license notices.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.Comp
public import MathlibExt.Probability.ConditionalKernelInformation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic cell disclosures and Gaussian block localization

A signal is drawn from a half-open cube with normalized volume and lifted into one more
coordinate by the square-root chart. At each step the experiment draws a fresh Gaussian
block and passes it, with its exact labels, to a finite-state rule indexed by the past.
Valid disclosures carry finite-range nested cell labels on every history, not just those
of positive likelihood. In the cell tree, heaviness tests the *supplied conditional law*,
whereas the uniform reference always comes from Lebesgue volume.

In dimension zero the coordinate space has one point, all cells are the whole space, and
the empty product gives volume one. A strict descendant still requires a level increase.

## References

* `GaussianInformation.lean`, lines 11–94, in the OpenAI `openai/math` repository:
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L11-L94
* `GaussianFiniteEntropy.lean`, lines 10–31 and 105–117, in the same repository:
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianFiniteEntropy.lean#L10-L31
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianFiniteEntropy.lean#L105-L117
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MathlibExt.Probability.DyadicCellLocalization

open SubsphereRegression

/-- The unlifted coordinates, with their product Borel structure and volume. -/
abbrev Coordinate (n : ℕ) := Fin n → ℝ

/-- A level-`J` label has one index in `{0, …, 2 ^ J - 1}` for each coordinate. -/
structure Cell (n : ℕ) where
  /-- The number of successive bisections in each coordinate. -/
  level : ℕ
  /-- The position in the depth-`level` grid for each coordinate. -/
  index : Fin n → Fin (2 ^ level)

/-- The discrete measurable structure on the cell labels. -/
instance (n : ℕ) : MeasurableSpace (Cell n) := ⊤

/-- The level-zero cell. -/
@[expose] def rootCell (n : ℕ) : Cell n := ⟨0, fun _ ↦ ⟨0, Nat.zero_lt_one⟩⟩

/-- The half-open cube `[-1 / (2√n), 1 / (2√n)) ^ n`, expressed with the common scale
factor `1 / √n`. In particular, the empty product of intervals is the whole space. -/
@[expose] noncomputable def initialCube (n : ℕ) : Set (Coordinate n) :=
  Set.univ.pi fun _ ↦ Set.Ico ((-1 / 2 : ℝ) / Real.sqrt n) ((1 / 2 : ℝ) / Real.sqrt n)

/-- Coordinatewise membership in the initial half-open cube. -/
theorem mem_initialCube {n : ℕ} {z : Coordinate n} :
    z ∈ initialCube n ↔ ∀ i : Fin n,
      (-1 / 2 : ℝ) / Real.sqrt n ≤ z i ∧ z i < (1 / 2 : ℝ) / Real.sqrt n := by
  simp [initialCube, Set.mem_pi]

/-- The half-open box with the given indices in the initial cube. Its side length for `n > 0`
is `1 / (√n * 2 ^ level)`. -/
@[expose] noncomputable def Cell.carrier {n : ℕ} (Q : Cell n) : Set (Coordinate n) :=
  Set.univ.pi fun i ↦
    Set.Ico (((Q.index i : ℝ) / (2 : ℝ) ^ Q.level - 1 / 2) / Real.sqrt n)
      ((((Q.index i : ℝ) + 1) / (2 : ℝ) ^ Q.level - 1 / 2) / Real.sqrt n)

/-- The lower endpoint belongs to a cell and the upper endpoint does not, coordinatewise. -/
theorem Cell.mem_carrier {n : ℕ} {Q : Cell n} {z : Coordinate n} :
    z ∈ Q.carrier ↔ ∀ i,
      ((Q.index i : ℝ) / (2 : ℝ) ^ Q.level - 1 / 2) / Real.sqrt n ≤ z i ∧
      z i < (((Q.index i : ℝ) + 1) / (2 : ℝ) ^ Q.level - 1 / 2) / Real.sqrt n := by
  simp [Cell.carrier, Set.mem_pi]

/-- The geometric root is exactly the initial cube. -/
@[simp] theorem rootCell_carrier (n : ℕ) : (rootCell n).carrier = initialCube n := by
  ext z
  norm_num [Cell.mem_carrier, mem_initialCube, rootCell]

/-- Cells are measurable for the product Borel structure on the coordinates. -/
theorem Cell.measurableSet_carrier {n : ℕ} (Q : Cell n) : MeasurableSet Q.carrier :=
  MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ico

/-- The Lebesgue volume of a cell is its side length raised to the dimension; at `n = 0`
this is one, even though the totalized side length is zero. -/
theorem Cell.volume_carrier {n : ℕ} (Q : Cell n) :
    volume Q.carrier = ENNReal.ofReal (1 / (Real.sqrt n * 2 ^ Q.level)) ^ n := by
  have hlength (i : Fin n) :
      (((Q.index i : ℝ) + 1) / (2 : ℝ) ^ Q.level - 1 / 2) / Real.sqrt n -
        ((Q.index i : ℝ) / (2 : ℝ) ^ Q.level - 1 / 2) / Real.sqrt n =
      1 / (Real.sqrt n * 2 ^ Q.level) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) Q.carrier = _
  rw [Cell.carrier, Measure.pi_pi]
  simp only [Real.volume_Ico, hlength, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The uniform reference measure in a cell: Lebesgue volume conditioned on its carrier. -/
@[expose] noncomputable def uniformCell {n : ℕ} (Q : Cell n) : Measure (Coordinate n) :=
  ProbabilityTheory.cond volume Q.carrier

/-- The uniform reference is a probability measure, including on a zero-dimensional cell. -/
instance {n : ℕ} (Q : Cell n) : IsProbabilityMeasure (uniformCell Q) := by
  refine ⟨?_⟩
  simp only [uniformCell, ProbabilityTheory.cond, smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, Q.volume_carrier]
  by_cases hn : n = 0
  · simp [hn]
  · have hdim : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hwidth : (0 : ℝ) < 1 / (Real.sqrt n * 2 ^ Q.level) :=
      div_pos zero_lt_one (mul_pos (Real.sqrt_pos.2 hdim) (pow_pos (by norm_num) _))
    exact ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hwidth).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- The initial law is normalized Lebesgue volume on the root cube. -/
noncomputable def cubePrior (n : ℕ) : Measure (Coordinate n) := uniformCell (rootCell n)

/-- The initial law conditions Lebesgue volume on the half-open initial cube. -/
theorem cubePrior_eq_cond (n : ℕ) :
    cubePrior n = ProbabilityTheory.cond volume (initialCube n) := by
  simp [cubePrior, uniformCell]

/-- The initial law is a probability measure. -/
instance (n : ℕ) : IsProbabilityMeasure (cubePrior n) := by
  unfold cubePrior
  infer_instance

/-- Lift `z` to `(z, √(1 - ∑ i, (z i)^2))`. The sum is the squared Euclidean norm,
not the squared supremum norm on the coordinate product. The real square root is totalized. -/
@[expose] noncomputable def chart {n : ℕ} (z : Coordinate n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (Real.sqrt (1 - ∑ i, z i ^ 2)) z)

/-- The square-root chart is continuous on the entire coordinate space. -/
theorem continuous_chart (n : ℕ) : Continuous (chart (n := n)) := by
  have hlast : Continuous (fun z : Coordinate n ↦ Real.sqrt (1 - ∑ i, z i ^ 2)) := by
    fun_prop
  have hcoords : Continuous (fun z : Coordinate n ↦
      fun i : Fin (n + 1) ↦ Fin.lastCases (motive := fun _ ↦ ℝ)
        (Real.sqrt (1 - ∑ i, z i ^ 2)) z i) := by
    apply continuous_pi
    intro i
    refine Fin.lastCases (motive := fun i ↦ Continuous (fun z : Coordinate n ↦
      Fin.lastCases (motive := fun _ ↦ ℝ) (Real.sqrt (1 - ∑ j, z j ^ 2)) z i))
      ?_ (fun j ↦ ?_) i
    · simpa only [Fin.lastCases_last] using hlast
    · simpa only [Fin.lastCases_castSucc] using
        (continuous_apply j : Continuous (fun z : Coordinate n ↦ z j))
  have htoLp : Continuous (WithLp.toLp 2 :
      (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) :=
    PiLp.continuous_toLp 2 _
  exact htoLp.comp hcoords

/-- A full finite history records one state in `Fin N` from each of the first `t` blocks. -/
abbrev History (N t : ℕ) := Fin t → Fin N

/-- Restrict a history to its first `s` entries. -/
@[expose] def History.prefix {N s t : ℕ} (w : History N t) (hs : s ≤ t) : History N s :=
  fun j ↦ w ⟨j, Nat.lt_of_lt_of_le j.isLt hs⟩

/-- A randomized finite-state rule sees exactly `n / 16` rows in dimension `n + 1` and their
exact labels. It is a native Markov kernel on those observations. -/
abbrev BlockRule (n N : ℕ) :=
  {κ : Kernel (Rows (n / 16) (n + 1) × (Fin (n / 16) → ℝ)) (Fin N) // IsMarkovKernel κ}

/-- The rule at block `i` may depend on the `i` preceding states, but not on future ones. -/
abbrev Rules (n N t : ℕ) := ∀ i : Fin t, History N i.val → BlockRule n N

/-- The block observation consists of the fresh rows and their exact inner products with
`chart z`. The observation map is jointly measurable in the coordinates and rows. -/
theorem measurable_observation (n : ℕ) :
    Measurable (fun p : Coordinate n × Rows (n / 16) (n + 1) ↦
      (p.2, rowLabels p.2 (chart p.1))) :=
  measurable_snd.prodMk (measurable_rowLabels.comp
    (measurable_snd.prodMk ((continuous_chart n).measurable.comp measurable_fst)))

/-- The state law given the unlifted signal, after drawing a fresh independent standard
Gaussian block, attaching exact labels and sampling from the rule. -/
@[expose] noncomputable def BlockRule.onSignal {n N : ℕ} (rule : BlockRule n N) :
    Kernel (Coordinate n) (Fin N) :=
  rule.val.comap (fun p ↦ (p.2, rowLabels p.2 (chart p.1))) (measurable_observation n) ∘ₖ
    (Kernel.id ×ₖ Kernel.const (Coordinate n)
      (FixedStream.rowsLaw (EuclideanSpace ℝ (Fin (n + 1))) (n / 16)))

/-- Integrating out the fresh Gaussian rows preserves normalization of a block rule. -/
instance {n N : ℕ} (rule : BlockRule n N) : IsMarkovKernel rule.onSignal := by
  let : IsMarkovKernel rule.val := rule.property
  unfold BlockRule.onSignal
  infer_instance

/-- The likelihood of a full history at a fixed signal is the product of the singleton
probabilities given the successive pasts. It is one for the empty history. -/
@[expose] noncomputable def historyLikelihood {n N t : ℕ} (rules : Rules n N t)
    (z : Coordinate n) (w : History N t) : ℝ≥0∞ :=
  ∏ i : Fin t, (rules i (w.prefix i.isLt.le)).onSignal z {w i}

/-- Each history likelihood is Borel measurable in the signal coordinates. -/
theorem measurable_historyLikelihood {n N t : ℕ} (rules : Rules n N t) (w : History N t) :
    Measurable (fun z ↦ historyLikelihood rules z w) := by
  let f (i : Fin t) (z : Coordinate n) := (rules i (w.prefix i.isLt.le)).onSignal z {w i}
  have hf (i : Fin t) : Measurable (f i) :=
    (rules i (w.prefix i.isLt.le)).onSignal.measurable_coe (measurableSet_singleton (w i))
  have hs (s : Finset (Fin t)) : Measurable (fun z ↦ ∏ i ∈ s, f i z) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (measurable_const : Measurable (fun _ : Coordinate n ↦ (1 : ℝ≥0∞)))
    | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (measurable_mul : Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1 * p.2)).comp
          ((hf i).prodMk ih)
  exact hs Finset.univ

/-- The joint law of the signal and full state history. Each history slice reweights the
cube prior by that history's likelihood at the signal. -/
@[expose] noncomputable def experimentLaw {n N t : ℕ} (rules : Rules n N t) :
    Measure (Coordinate n × History N t) :=
  ∑ w : History N t, ((cubePrior n).withDensity (fun z ↦ historyLikelihood rules z w)).map
    (fun z ↦ (z, w))

/-- At block `i` the disclosure may see the signal and the history through that block. -/
abbrev Disclosure (n N t : ℕ) := ∀ i : Fin t, Coordinate n → History N (i.val + 1) → Cell n

/-- Measurable, finite-range disclosures that contain the signal and are nested in time.
The pointwise conditions apply to every point in the cube and every history, even at
histories of zero likelihood. -/
structure ValidDisclosure {n N t : ℕ} (Q : Disclosure n N t) : Prop where
  /-- The label at each block is jointly measurable in the signal and the history. -/
  measurable (i : Fin t) :
    Measurable (fun p : Coordinate n × History N (i.val + 1) ↦ Q i p.1 p.2)
  /-- Each block uses finitely many cell labels over its whole input space. -/
  finite_range (i : Fin t) :
    (Set.range (fun p : Coordinate n × History N (i.val + 1) ↦ Q i p.1 p.2)).Finite
  /-- For a signal in the initial cube, its disclosed cell contains it and lies in that cube. -/
  contains (i : Fin t) (z : Coordinate n) (_hz : z ∈ initialCube n)
      (w : History N (i.val + 1)) : z ∈ (Q i z w).carrier ∧ (Q i z w).carrier ⊆ initialCube n
  /-- For a signal in the initial cube, the later cell lies in the earlier cell at the
  corresponding history prefix. -/
  nested (i j : Fin t) (hij : i ≤ j) (z : Coordinate n) (_hz : z ∈ initialCube n)
      (w : History N (j.val + 1)) :
    (Q j z w).carrier ⊆ (Q i z (w.prefix (Nat.succ_le_succ hij))).carrier

/-- Attach the complete sequence of disclosures to the signal and state history. Its
pushforward of `experimentLaw` is the joint law with all the disclosures retained. -/
@[expose] def transcriptMap {n N t : ℕ} (Q : Disclosure n N t)
    (p : Coordinate n × History N t) : Coordinate n × (History N t × (Fin t → Cell n)) :=
  (p.1, (p.2, fun i ↦ Q i p.1 (p.2.prefix i.isLt)))

/-- A valid disclosure gives a measurable transcript map. -/
theorem ValidDisclosure.measurable_transcriptMap {n N t : ℕ} {Q : Disclosure n N t}
    (hQ : ValidDisclosure Q) : Measurable (transcriptMap Q) := by
  have hcells : Measurable (fun p : Coordinate n × History N t ↦
      fun i : Fin t ↦ Q i p.1 (p.2.prefix i.isLt)) := by
    apply measurable_pi_iff.mpr
    intro i
    have hp : Measurable (fun w : History N t ↦ w.prefix i.isLt) := measurable_of_countable _
    exact (hQ.measurable i).comp (measurable_fst.prodMk (hp.comp measurable_snd))
  exact measurable_fst.prodMk (measurable_snd.prodMk hcells)

/-- The last disclosed level at positive horizon, and level zero at horizon zero. -/
@[expose] def finalLevel {n N : ℕ} : {t : ℕ} → Disclosure n N t → Coordinate n → History N t → ℕ
  | 0, _, _, _ => 0
  | t + 1, Q, z, w => (Q (Fin.last t) z w).level

/-- A strict descendant has greater level and carrier contained in the starting cell. -/
@[expose] def StrictDescendant {n : ℕ} (Q R : Cell n) : Prop :=
  Q.level < R.level ∧ R.carrier ⊆ Q.carrier

/-- The heavy-mass cutoff for a level increment `d` in dimension `n` is `2 ^ (-n * d / 2)`.
The exponent is real, with no integer rounding. -/
@[expose] noncomputable def heavyThreshold (n d : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℝ) * (d : ℝ) / 2)

/-- In dimension zero the heavy-mass cutoff is one at every level increment. -/
@[simp] theorem heavyThreshold_zero_dim (d : ℕ) : heavyThreshold 0 d = 1 := by
  simp [heavyThreshold]

/-- The heavy-mass cutoff is below one in positive dimension at a positive level increment. -/
theorem heavyThreshold_lt_one {n d : ℕ} (hn : 0 < n) (hd : 0 < d) : heavyThreshold n d < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hexp : -(n : ℝ) * (d : ℝ) / 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hn') hd') (by norm_num)
  simpa only [heavyThreshold, Real.rpow_zero] using
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp

/-- A strict descendant is heavy if `(conditionalLaw R.carrier).toReal` strictly exceeds
 the cutoff. For example, pass `ProbabilityTheory.cond P E` for a current conditioning event
 `E`; the predicate does not use the unconditional mass under `P`. For an arbitrary supplied
 measure, `ENNReal.toReal` sends infinite mass to zero. -/
@[expose] def Heavy {n : ℕ} (conditionalLaw : Measure (Coordinate n)) (Q R : Cell n) : Prop :=
  StrictDescendant Q R ∧ heavyThreshold n (R.level - Q.level) < (conditionalLaw R.carrier).toReal

/-- A heavy descendant is first-heavy if no strictly intermediate ancestor is heavy for
that same starting cell and conditional law. -/
@[expose] def FirstHeavy {n : ℕ} (conditionalLaw : Measure (Coordinate n)) (Q R : Cell n) : Prop :=
  Heavy conditionalLaw Q R ∧ ∀ E : Cell n, StrictDescendant E R → ¬ Heavy conditionalLaw Q E

end MathlibExt.Probability.DyadicCellLocalization
