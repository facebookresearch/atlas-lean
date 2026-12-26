/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.ProductMeasure

import MathlibExt.Probability.LawIteratedLogarithm
import MathlibExt.Probability.Donsker
import MathlibExt.Probability.OrnsteinUhlenbeck
import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
import MathlibExt.Probability.BrownianMotionExistence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Critical fitness in the Guiol–Machado–Schinazi species survival model

* `WantedExt.Biology.CriticalFitnessLILWanted.criticalFitness_lil`
-/

@[expose] public section

namespace WantedExt.Biology.CriticalFitnessLILWanted

open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval

/-- A noise sample assigns a number `u (n, i) ∈ [0, 1]` to every step `n` and coordinate
`i ∈ {0, 1}`. At each step, coordinate `0` chooses birth or death and coordinate `1` supplies
the newborn fitness. Species are identified by their birth step. -/
abbrev Noise := (ℕ × Fin 2) → unitInterval

/-- Independent uniform `[0,1]` coordinates at every step. -/
noncomputable def noiseLaw : Measure Noise :=
  Measure.infinitePi (fun _ : ℕ × Fin 2 => (volume : Measure unitInterval))

instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

/-- Remove a species of minimum fitness, or leave an empty population empty.
Ties may be resolved arbitrarily. Under the model's independent uniform fitnesses, ties have
probability zero; the definition does not use this. -/
noncomputable def removeLeastFit (s : Finset ℕ) (fitness : ℕ → ℝ) : Finset ℕ := by
  classical
  exact if hs : s.Nonempty then s.erase (s.exists_min_image fitness hs).choose else s

/-- The empty-start population of the Guiol–Machado–Schinazi (GMS) model after `n` steps, driven by
the noise sample `u`. Step `n` is a birth exactly when `u (n, 0) < p`, and then adds species `n`
with fitness `u (n, 1)`; otherwise it is a death, which removes the least fit living species and
leaves an empty population empty. Ben-Ari, Matzavinos and Roitershtein (Electron. Commun. Probab. 16
(2011), Section 1) define this model for `p > 1/2`, starting with no species. -/
noncomputable def population (p : ℝ) (u : Noise) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
      if (u (n, 0) : ℝ) < p then insert n (population p u n)
      else removeLeastFit (population p u n) (fun i => (u (i, 1) : ℝ))

/-- `Lₙ`: the number of species of `population p u n` (birth probability `p`) alive after `n` steps
with fitness strictly below `f`. Ben-Ari, Matzavinos and Roitershtein (Electron. Commun. Probab. 16
(2011), Section 1) define `Lₙ` for `p > 1/2`, `q = 1 - p`, a fixed `f ∈ (0, 1)` and a start with no
species. -/
noncomputable def lowCount (p f : ℝ) (n : ℕ) (u : Noise) : ℕ := by
  classical
  exact ((population p u n).filter (fun i => (u (i, 1) : ℝ) < f)).card

/-- `Rₙ`: the number of species of `population p u n` (birth probability `p`) alive after `n` steps
with fitness at least `f`. Ben-Ari, Matzavinos and Roitershtein (Electron. Commun. Probab. 16
(2011), Section 1) define `Rₙ` for `p > 1/2`, `q = 1 - p`, a fixed `f ∈ (0, 1)` and a start with no
species. -/
noncomputable def highCount (p f : ℝ) (n : ℕ) (u : Noise) : ℕ := by
  classical
  exact ((population p u n).filter (fun i => f ≤ (u (i, 1) : ℝ))).card

/-- `Bₙ`: the number of species with fitness at least `f` born during steps `0, …, n - 1` of
`population p u` (birth probability `p`), where step `i` is a birth exactly when `u (i, 0) < p`.
Ben-Ari, Matzavinos and Roitershtein (Electron. Commun. Probab. 16 (2011), Section 1) define `Bₙ`
for `p > 1/2`, `q = 1 - p`, a fixed `f ∈ (0, 1)` and a start with no species. -/
noncomputable def highBirths (p f : ℝ) (n : ℕ) (u : Noise) : ℕ := by
  classical
  exact ((Finset.range n).filter
    (fun i => (u (i, 0) : ℝ) < p ∧ f ≤ (u (i, 1) : ℝ))).card

/-- The critical fitness `q / p`, where `q = 1 - p`; for `p = 0` the value is taken to be `0`.
Ben-Ari, Matzavinos and Roitershtein (Electron. Commun. Probab. 16 (2011), Section 1) define the
critical value `f_c = q / p` for `p > 1/2`. -/
noncomputable def criticalFitness (p : ℝ) : ℝ := (1 - p) / p

/-- The real-valued difference `Bₙ - Rₙ` at the critical fitness `f_c = criticalFitness p`, where
`Bₙ = highBirths p f_c n u` and `Rₙ = highCount p f_c n u`; it counts actual fit deaths. Death
attempts on an empty population do not contribute. Ben-Ari, Matzavinos and Roitershtein (Electron.
Commun. Probab. 16 (2011), Section 1) define `Bₙ - Rₙ` at `f = f_c` for `p > 1/2`, `q = 1 - p` and a
start with no species. -/
noncomputable def fitLoss (p : ℝ) (n : ℕ) (u : Noise) : ℝ :=
  (highBirths p (criticalFitness p) n u : ℝ) -
    (highCount p (criticalFitness p) n u : ℝ)

/-- Critical low-population transition kernel: up and down each have probability `q = 1 - p`, and
holding has probability `1 - 2q`. A downward step from `0` stays at `0`, so from `0` the chain moves
up with probability `q` and stays with probability `1 - q`. These are the transitions of `L` at
`f = f_c` given by Ben-Ari, Matzavinos and Roitershtein (Electron. Commun. Probab. 16 (2011),
Section 1) for `1/2 < p < 1`; for other `p`, negative weights are replaced by `0`. -/
noncomputable def lowKernel (p : ℝ) : Kernel ℕ ℕ where
  toFun k := ENNReal.ofReal (1 - p) • Measure.dirac (k + 1) +
    ENNReal.ofReal (1 - p) • Measure.dirac (k - 1) +
    ENNReal.ofReal (2 * p - 1) • Measure.dirac k
  measurable' := measurable_of_countable _

section Helpers

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

private lemma mem_population_lt {p : ℝ} {u : Noise} {n i : ℕ}
    (hi : i ∈ population p u n) : i < n := by
  classical
  induction n with
  | zero => simp [population] at hi
  | succ n ih =>
    rw [population] at hi
    split at hi
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Nat.lt_succ_self _
      · exact (ih hi).trans (Nat.lt_succ_self _)
    · unfold removeLeastFit at hi
      split at hi
      · exact (ih (Finset.mem_erase.1 hi).2).trans (Nat.lt_succ_self _)
      · exact (ih hi).trans (Nat.lt_succ_self _)

private lemma removeLeastFit_subset (s : Finset ℕ) (g : ℕ → ℝ) :
    removeLeastFit s g ⊆ s := by
  classical
  unfold removeLeastFit
  split
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

private lemma card_removeLeastFit (s : Finset ℕ) (g : ℕ → ℝ) :
    (removeLeastFit s g).card = s.card - 1 := by
  classical
  unfold removeLeastFit
  split
  · exact Finset.card_erase_of_mem (Finset.exists_min_image s g ‹s.Nonempty›).choose_spec.1
  · have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 ‹¬s.Nonempty›
    simp [hs]

private lemma card_filter_removeLeastFit (s : Finset ℕ) (g : ℕ → ℝ) (f : ℝ) :
    ((removeLeastFit s g).filter (fun i => g i < f)).card =
      (s.filter (fun i => g i < f)).card - 1 := by
  classical
  unfold removeLeastFit
  split
  · rename_i hs
    let m := (s.exists_min_image g hs).choose
    have hm := (s.exists_min_image g hs).choose_spec
    change ((s.erase m).filter _).card = _
    rw [Finset.filter_erase]
    by_cases h : g m < f
    · exact Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hm.1, h⟩)
    · have hz : s.filter (fun i => g i < f) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro i hi
        obtain ⟨his, hif⟩ := Finset.mem_filter.1 hi
        exact h ((hm.2 i his).trans_lt hif)
      simp [hz]
  · have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 ‹¬s.Nonempty›
    simp [hs]

private lemma lowCount_succ (p f : ℝ) (u : Noise) (n : ℕ) :
    lowCount p f (n + 1) u =
      if (u (n, 0) : ℝ) < p then
        if (u (n, 1) : ℝ) < f then lowCount p f n u + 1 else lowCount p f n u
      else lowCount p f n u - 1 := by
  classical
  rw [lowCount, population]
  split
  · rw [Finset.filter_insert]
    split
    · have hnot : n ∉ (population p u n).filter (fun i => (u (i, 1) : ℝ) < f) :=
        fun hn => (Nat.lt_irrefl n) (mem_population_lt (Finset.mem_filter.mp hn).1)
      rw [Finset.card_insert_of_notMem hnot]
      rfl
    · rfl
  · exact card_filter_removeLeastFit _ _ _

private lemma card_population_succ (p : ℝ) (u : Noise) (n : ℕ) :
    (population p u (n + 1)).card =
      if (u (n, 0) : ℝ) < p then (population p u n).card + 1
      else (population p u n).card - 1 := by
  classical
  rw [population]
  split
  · exact Finset.card_insert_of_notMem fun hn => (Nat.lt_irrefl n) (mem_population_lt hn)
  · exact card_removeLeastFit _ _

private lemma highBirths_succ (p f : ℝ) (u : Noise) (n : ℕ) :
    highBirths p f (n + 1) u = highBirths p f n u +
      if (u (n, 0) : ℝ) < p ∧ f ≤ (u (n, 1) : ℝ) then 1 else 0 := by
  classical
  rw [highBirths, Finset.range_add_one, Finset.filter_insert]
  split
  · have hnot : n ∉ (Finset.range n).filter
        (fun i => (u (i, 0) : ℝ) < p ∧ f ≤ (u (i, 1) : ℝ)) :=
      fun hn => (Nat.lt_irrefl n) (Finset.mem_range.1 (Finset.mem_filter.mp hn).1)
    rw [Finset.card_insert_of_notMem hnot]
    rfl
  · simp [highBirths]

private lemma card_population_eq (p f : ℝ) (u : Noise) (n : ℕ) :
    (population p u n).card = lowCount p f n u + highCount p f n u := by
  classical
  simpa only [lowCount, highCount, not_lt] using
    (Finset.card_filter_add_card_filter_not (s := population p u n)
      (p := fun i => (u (i, 1) : ℝ) < f)).symm

private lemma absent_after (p : ℝ) (u : Noise) (i N : ℕ) (hN : i < N)
    (hi : i ∉ population p u N) : ∀ n ≥ N, i ∉ population p u n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hi
  | succ n hn ih =>
    classical
    rw [population]
    split
    · simpa [show i ≠ n by omega] using ih
    · exact fun hm => ih (removeLeastFit_subset _ _ hm)

private lemma extinction_of_zero (p f : ℝ) (u : Noise)
    (hzero : ∀ N : ℕ, ∃ n ≥ N, lowCount p f n u = 0) (i : ℕ)
    (hfit : (u (i, 1) : ℝ) < f) :
    ∃ N ≥ i + 1, ∀ n ≥ N, i ∉ population p u n := by
  obtain ⟨N, hN, hz⟩ := hzero (i + 1)
  refine ⟨N, hN, absent_after p u i N (by omega) fun hi => ?_⟩
  classical
  exact (Finset.card_eq_zero.1 hz ▸ Finset.mem_filter.2 ⟨hi, hfit⟩ :
    i ∈ (∅ : Finset ℕ)) |> Finset.notMem_empty i

private noncomputable def lowStep (p f : ℝ) (n : ℕ) (u : Noise) : ℝ :=
  if (u (n, 0) : ℝ) < p then
    if (u (n, 1) : ℝ) < f then -1 else 0
  else 1

private noncomputable def totalStep (p : ℝ) (n : ℕ) (u : Noise) : ℝ :=
  if (u (n, 0) : ℝ) < p then -1 else 1

private noncomputable def walk (X : ℕ → Noise → ℝ) (n : ℕ) (u : Noise) : ℝ :=
  ∑ i ∈ Finset.range n, X i u

private noncomputable def walkMax (X : ℕ → Noise → ℝ) (n : ℕ) (u : Noise) : ℝ :=
  partialSups (fun k => walk X k u) n

private lemma walk_succ (X : ℕ → Noise → ℝ) (u : Noise) (n : ℕ) :
    walk X (n + 1) u = walk X n u + X n u := Finset.sum_range_succ _ _

/- Subtracting the unrestricted walk from its running maximum reflects the walk at zero. -/
private lemma walkMax_sub_walk_succ (X : ℕ → Noise → ℝ) (u : Noise) (n : ℕ) :
    walkMax X (n + 1) u - walk X (n + 1) u =
      max (walkMax X n u - walk X n u - X n u) 0 := by
  have h := partialSups_succ (fun k => walk X k u) n
  change walkMax X (n + 1) u = max (walkMax X n u) (walk X (n + 1) u) at h
  rw [h, ← max_sub_sub_right, sub_self, walk_succ, ← sub_sub]

private lemma cast_pred_eq_max (n : ℕ) : ((n - 1 : ℕ) : ℝ) = max ((n : ℝ) - 1) 0 := by
  cases n <;> simp

private lemma cast_lowCount (p f : ℝ) (u : Noise) (n : ℕ) :
    (lowCount p f n u : ℝ) = walkMax (lowStep p f) n u - walk (lowStep p f) n u := by
  induction n with
  | zero => simp [lowCount, population, walkMax, walk]
  | succ n ih =>
    rw [walkMax_sub_walk_succ, lowCount_succ, ← ih]
    by_cases hb : (u (n, 0) : ℝ) < p
    · by_cases hf : (u (n, 1) : ℝ) < f
      · simp [lowStep, hb, hf, max_eq_left (show 0 ≤ (lowCount p f n u : ℝ) + 1 by positivity)]
      · simp [lowStep, hb, hf]
    · simp [lowStep, hb, cast_pred_eq_max]

private lemma cast_population_card (p : ℝ) (u : Noise) (n : ℕ) :
    ((population p u n).card : ℝ) = walkMax (totalStep p) n u - walk (totalStep p) n u := by
  induction n with
  | zero => simp [population, walkMax, walk]
  | succ n ih =>
    rw [walkMax_sub_walk_succ, card_population_succ, ← ih]
    by_cases hb : (u (n, 0) : ℝ) < p
    · simp [totalStep, hb, max_eq_left (show 0 ≤ ((population p u n).card : ℝ) + 1 by positivity)]
    · simp [totalStep, hb, cast_pred_eq_max]

private lemma cast_highBirths (p f : ℝ) (u : Noise) (n : ℕ) :
    (highBirths p f n u : ℝ) = walk (lowStep p f) n u - walk (totalStep p) n u := by
  induction n with
  | zero => simp [highBirths, walk]
  | succ n ih =>
    rw [highBirths_succ, Nat.cast_add, ih, walk_succ, walk_succ]
    by_cases hb : (u (n, 0) : ℝ) < p
    · by_cases hf : (u (n, 1) : ℝ) < f <;>
        simp [lowStep, totalStep, hb, hf, not_le.2, le_of_not_gt]; ring
    · simp [lowStep, totalStep, hb]

/- The low-population reflection counts death attempts when the low population is empty.
The total-population reflection removes the attempts when the whole population is empty. -/
private lemma fitLoss_eq (p : ℝ) (u : Noise) (n : ℕ) :
    fitLoss p n u =
      walkMax (lowStep p (criticalFitness p)) n u - walkMax (totalStep p) n u := by
  have hc := congrArg (fun k : ℕ => (k : ℝ)) (card_population_eq p (criticalFitness p) u n)
  push_cast at hc
  rw [cast_population_card, cast_lowCount] at hc
  rw [fitLoss, cast_highBirths]
  linarith

private noncomputable def row (n : ℕ) (u : Noise) (j : Fin 2) : unitInterval := u (n, j)

private noncomputable def rowLaw : Measure (Fin 2 → unitInterval) :=
  Measure.infinitePi fun _ => volume

private lemma measurable_row (n : ℕ) : Measurable (row n) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (n, j)

/- Grouping the coordinates by time gives independent rows, each with two uniform coordinates. -/
private lemma map_rows :
    noiseLaw.map (fun u n => row n u) = Measure.infinitePi (fun _ : ℕ => rowLaw) :=
  Measure.infinitePi_map_curry (fun _ : ℕ => fun _ : Fin 2 => volume)

private lemma row_hasLaw (n : ℕ) : HasLaw (row n) rowLaw noiseLaw := by
  let : IsProbabilityMeasure rowLaw := by unfold rowLaw; infer_instance
  refine ⟨(measurable_row n).aemeasurable, ?_⟩
  have hm : Measurable (fun u n => row n u) := measurable_pi_iff.2 measurable_row
  rw [show row n = (fun v : ℕ → Fin 2 → unitInterval => v n) ∘
      (fun u n => row n u) from rfl, ← Measure.map_map (measurable_pi_apply n) hm, map_rows,
    Measure.infinitePi_map_eval]

private lemma row_indep : iIndepFun row noiseLaw := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_row, map_rows]
  simp_rw [fun n => (row_hasLaw n).map_eq]

private noncomputable def chooseStep {A : Type*} (p f : ℝ) (a b c : A)
    (v : Fin 2 → unitInterval) : A :=
  if (v 0 : ℝ) < p then if (v 1 : ℝ) < f then a else c else b

private lemma measurable_chooseStep {A : Type*} [MeasurableSpace A] (p f : ℝ) (a b c : A) :
    Measurable (chooseStep p f a b c) := by
  unfold chooseStep
  apply Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply 0))
    measurable_const)
  · exact Measurable.ite (measurableSet_lt
      (measurable_subtype_coe.comp (measurable_pi_apply 1)) measurable_const)
      measurable_const measurable_const
  · exact measurable_const

private lemma map_chooseStep {A : Type*} [MeasurableSpace A] (p f : unitInterval) (a b c : A) :
    rowLaw.map (chooseStep p f a b c) =
      ENNReal.ofReal ((p : ℝ) * f) • Measure.dirac a +
      ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac b +
      ENNReal.ofReal ((p : ℝ) * (1 - (f : ℝ))) • Measure.dirac c := by
  classical
  let V : Measure unitInterval := volume
  let B := Set.Iio p
  let F := Set.Iio f
  let G := Set.Ici f
  let D := Set.Ici p
  let A₁ := B ×ˢ F
  let A₂ := D ×ˢ (Set.univ : Set unitInterval)
  let A₃ := B ×ˢ G
  let e := fun v : Fin 2 → unitInterval => (v 0, v 1)
  have he : Measurable e := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hmap : rowLaw.map e = V.prod V := Measure.infinitePi_map_eval_prod (by decide)
  ext s hs
  let s₁ := if a ∈ s then A₁ else ∅
  let s₂ := if b ∈ s then A₂ else ∅
  let s₃ := if c ∈ s then A₃ else ∅
  have hs₂ : MeasurableSet s₂ := by
    dsimp [s₂, A₂, D]
    split
    · exact measurableSet_Ici.prod MeasurableSet.univ
    · exact MeasurableSet.empty
  have hs₃ : MeasurableSet s₃ := by
    dsimp [s₃, A₃, B, G]
    split
    · exact measurableSet_Iio.prod measurableSet_Ici
    · exact MeasurableSet.empty
  have hpre : chooseStep p f a b c ⁻¹' s = e ⁻¹' (s₁ ∪ s₂ ∪ s₃) := by
    ext v
    by_cases hp : v 0 < p <;> by_cases hf : v 1 < f <;>
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s <;>
      simp [chooseStep, e, s₁, s₂, s₃, A₁, A₂, A₃, B, D, F, G, hp, hf, ha, hb, hc,
        le_of_not_gt, not_le.2]
  have hs₁ : MeasurableSet s₁ := by
    dsimp [s₁, A₁, B, F]
    split
    · exact measurableSet_Iio.prod measurableSet_Iio
    · exact MeasurableSet.empty
  have hdis₁₂ : Disjoint s₁ s₂ := by
    apply Set.disjoint_left.2
    intro v hv hw
    have hlt : v.1 < p := by
      by_cases ha : a ∈ s
      · exact (show v.1 < p ∧ v.2 < f by simpa [s₁, A₁, B, F, ha] using hv).1
      · simp [s₁, ha] at hv
    have hle : p ≤ v.1 := by
      by_cases hb : b ∈ s
      · simpa [s₂, A₂, D, hb] using hw
      · simp [s₂, A₂, hb] at hw
    exact hlt.not_ge hle
  have hdis₁₂₃ : Disjoint (s₁ ∪ s₂) s₃ := by
    apply Set.disjoint_left.2
    intro v hv hw
    have hw' : v.1 < p ∧ f ≤ v.2 := by
      by_cases hc : c ∈ s
      · simpa [s₃, A₃, B, G, hc] using hw
      · simp [s₃, A₃, hc] at hw
    rcases hv with hv | hv
    · have hv' : v.1 < p ∧ v.2 < f := by
        by_cases ha : a ∈ s
        · simpa [s₁, A₁, B, F, ha] using hv
        · simp [s₁, A₁, ha] at hv
      exact hv'.2.not_ge hw'.2
    · have hv' : p ≤ v.1 := by
        by_cases hb : b ∈ s
        · simpa [s₂, A₂, D, hb] using hv
        · simp [s₂, A₂, hb] at hv
      exact hw'.1.not_ge hv'
  rw [Measure.map_apply (measurable_chooseStep _ _ _ _ _) hs, hpre,
    ← Measure.map_apply he ((hs₁.union hs₂).union hs₃), hmap,
    measure_union hdis₁₂₃ hs₃, measure_union hdis₁₂ hs₂]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s <;>
    simp [s₁, s₂, s₃, A₁, A₂, A₃, B, D, F, G, V, ha, hb, hc, Measure.prod_prod,
      ← ENNReal.ofReal_mul (show 0 ≤ (p : ℝ) from p.property.1)]

private lemma criticalBounds {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    0 ≤ criticalFitness p ∧ criticalFitness p ≤ 1 := by
  have hp0 : 0 < p := by linarith
  exact ⟨div_nonneg (by linarith) hp0.le, (div_le_iff₀ hp0).2 (by linarith)⟩

private lemma map_chooseStep_critical {A : Type*} [MeasurableSpace A]
    {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (a b c : A) :
    rowLaw.map (chooseStep p (criticalFitness p) a b c) =
      ENNReal.ofReal (1 - p) • Measure.dirac a +
      ENNReal.ofReal (1 - p) • Measure.dirac b +
      ENNReal.ofReal (2 * p - 1) • Measure.dirac c := by
  have hp0 : 0 < p := by linarith
  have hpf : p * criticalFitness p = 1 - p := by
    simp [criticalFitness, mul_div_cancel₀, hp0.ne']
  have hc : p * (1 - criticalFitness p) = 2 * p - 1 := by linarith [mul_sub p 1 (criticalFitness p)]
  simpa only [hpf, hc] using
    (map_chooseStep (⟨p, hp0.le, hp1.le⟩ : unitInterval) ⟨criticalFitness p, criticalBounds hp hp1⟩
      a b c)

private lemma lowKernel_markov {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    IsMarkovKernel (lowKernel p) := by
  refine ⟨fun k => ⟨?_⟩⟩
  change (ENNReal.ofReal (1 - p) • Measure.dirac (k + 1) +
    ENNReal.ofReal (1 - p) • Measure.dirac (k - 1) +
    ENNReal.ofReal (2 * p - 1) • Measure.dirac k) Set.univ = 1
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by linarith : 0 ≤ 1 - p) (by linarith : 0 ≤ 1 - p),
    ← ENNReal.ofReal_add (by linarith : 0 ≤ (1 - p) + (1 - p)) (by linarith : 0 ≤ 2 * p - 1)]
  norm_num [show (1 - p) + (1 - p) + (2 * p - 1) = 1 by ring]

private lemma lowStep_measurable (p f : ℝ) (n : ℕ) : Measurable (lowStep p f n) :=
  (measurable_chooseStep p f (-1 : ℝ) 1 0).comp (measurable_row n)

private lemma lowStep_indep (p f : ℝ) : iIndepFun (lowStep p f) noiseLaw :=
  row_indep.comp (fun _ => chooseStep p f (-1 : ℝ) 1 0) (fun _ => measurable_chooseStep ..)

private lemma lowStep_law {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) :
    HasLaw (lowStep p (criticalFitness p) n)
      (ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (1 - p) • Measure.dirac 1 +
      ENNReal.ofReal (2 * p - 1) • Measure.dirac 0) noiseLaw := by
  refine ⟨(lowStep_measurable _ _ _).aemeasurable, ?_⟩
  change noiseLaw.map (chooseStep p (criticalFitness p) (-1 : ℝ) 1 0 ∘ row n) = _
  rw [← Measure.map_map (measurable_chooseStep ..) (measurable_row n), (row_hasLaw n).map_eq,
    map_chooseStep_critical hp hp1]

private lemma totalStep_as_choose (p : ℝ) (n : ℕ) :
    totalStep p n = chooseStep p 0 (-1 : ℝ) 1 (-1) ∘ row n := by
  funext u
  have hn : ¬ (u (n, 1) : ℝ) < 0 := (u (n, 1)).property.1.not_gt
  by_cases hb : (u (n, 0) : ℝ) < p <;> simp [totalStep, chooseStep, row, hb, hn]

private lemma totalStep_measurable (p : ℝ) (n : ℕ) : Measurable (totalStep p n) := by
  rw [totalStep_as_choose]
  exact (measurable_chooseStep ..).comp (measurable_row n)

private lemma totalStep_indep (p : ℝ) : iIndepFun (totalStep p) noiseLaw := by
  have he : totalStep p = fun n => chooseStep p 0 (-1 : ℝ) 1 (-1) ∘ row n :=
    funext (totalStep_as_choose p)
  rw [he]
  exact row_indep.comp (fun _ => chooseStep p 0 (-1 : ℝ) 1 (-1))
    (fun _ => measurable_chooseStep ..)

private lemma totalStep_law {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) :
    HasLaw (totalStep p n)
      (ENNReal.ofReal (1 - p) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal p • Measure.dirac (-1)) noiseLaw := by
  have hp0 : 0 ≤ p := by linarith
  refine ⟨(totalStep_measurable p n).aemeasurable, ?_⟩
  rw [totalStep_as_choose, ← Measure.map_map (measurable_chooseStep ..) (measurable_row n),
    (row_hasLaw n).map_eq]
  simpa using (map_chooseStep (⟨p, hp0, hp1.le⟩ : unitInterval) 0 (-1 : ℝ) 1 (-1))

private lemma integral_three_atoms (g : ℝ → ℝ) (a b c : ℝ) {r s t : ℝ≥0∞}
    (hr : r ≠ ∞) (hs : s ≠ ∞) (ht : t ≠ ∞) :
    ∫ x, g x ∂(r • Measure.dirac a + s • Measure.dirac b + t • Measure.dirac c) =
      r.toReal * g a + s.toReal * g b + t.toReal * g c := by
  have hi (v : ℝ) {w : ℝ≥0∞} (hw : w ≠ ∞) :
      Integrable g (w • Measure.dirac v) :=
    (integrable_dirac (by simp)).smul_measure hw
  rw [integral_add_measure ((hi a hr).add_measure (hi b hs)) (hi c ht),
    integral_add_measure (hi a hr) (hi b hs)]
  simp [integral_smul_measure, smul_eq_mul]

private lemma lowStep_moments {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    noiseLaw[lowStep p (criticalFitness p) 0] = 0 ∧
      Var[lowStep p (criticalFitness p) 0; noiseLaw] = 2 * (1 - p) := by
  have h := lowStep_law hp hp1 0
  have hmean : noiseLaw[lowStep p (criticalFitness p) 0] = 0 := by
    have hm := integral_map h.aemeasurable (measurable_id.aestronglyMeasurable) (f := id)
    simp only [id_eq] at hm
    rw [← hm, h.map_eq, integral_three_atoms _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top]
    simp
  refine ⟨hmean, ?_⟩
  rw [variance_eq_integral h.aemeasurable, hmean]
  simp only [sub_zero]
  have hm := integral_map h.aemeasurable ((measurable_id.pow_const 2).aestronglyMeasurable)
  simp only [id_eq] at hm
  rw [← hm, h.map_eq, integral_three_atoms _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top]
  simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
  ring

private lemma totalStep_mean {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    noiseLaw[totalStep p 0] = 1 - 2 * p := by
  have h := totalStep_law hp hp1 0
  have hmap := integral_map h.aemeasurable (measurable_id.aestronglyMeasurable) (f := id)
  simp only [id_eq] at hmap
  rw [← hmap, h.map_eq]
  have hm := integral_three_atoms id 1 (-1) 0
    (r := ENNReal.ofReal (1 - p)) (s := ENNReal.ofReal p) (t := 0)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by simp)
  simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at hm
  linarith

private lemma measurable_lowCount (p f : ℝ) (n : ℕ) : Measurable (lowCount p f n) := by
  induction n with
  | zero =>
    have h : lowCount p f 0 = fun _ => 0 := by
      funext u
      simp [lowCount, population]
    rw [h]
    exact measurable_const
  | succ n ih =>
    have h : lowCount p f (n + 1) = fun u =>
        if (u (n, 0) : ℝ) < p then
          if (u (n, 1) : ℝ) < f then lowCount p f n u + 1 else lowCount p f n u
        else lowCount p f n u - 1 := funext (fun u => lowCount_succ p f u n)
    rw [h]
    apply Measurable.ite (measurableSet_lt
      (measurable_subtype_coe.comp (measurable_pi_apply (n, 0))) measurable_const)
    · exact Measurable.ite (measurableSet_lt
        (measurable_subtype_coe.comp (measurable_pi_apply (n, 1))) measurable_const)
        (ih.add_const 1) ih
    · exact ih.sub_const 1

private lemma lowCount_congr (p f : ℝ) {n : ℕ} {u v : Noise}
    (h : ∀ i < n, row i u = row i v) : lowCount p f n u = lowCount p f n v := by
  induction n with
  | zero => simp [lowCount, population]
  | succ n ih =>
    have he := h n (Nat.lt_succ_self _)
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    change u (n, 0) = v (n, 0) at h0
    change u (n, 1) = v (n, 1) at h1
    rw [lowCount_succ, lowCount_succ, h0, h1, ih (fun i hi => h i (by omega))]

/- The finite history factors through the rows before the next update. -/
private lemma condDistrib_lowCount {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) :
    HasCondDistrib (lowCount p (criticalFitness p) (n + 1))
      (fun u => fun i : Fin (n + 1) => lowCount p (criticalFitness p) i.val u)
      ((lowKernel p).comap
        (fun h : Fin (n + 1) → ℕ => h ⟨n, Nat.lt_succ_self n⟩)
        (measurable_pi_apply (X := fun _ : Fin (n + 1) => ℕ) ⟨n, Nat.lt_succ_self n⟩))
      noiseLaw := by
  classical
  let := lowKernel_markov hp hp1
  let : IsProbabilityMeasure rowLaw := by unfold rowLaw; infer_instance
  let f := criticalFitness p
  let H := fun u => fun i : Fin (n + 1) => lowCount p f i.val u
  let j : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let κ := (lowKernel p).comap (fun h : Fin (n + 1) → ℕ => h j) (measurable_pi_apply j)
  let E := fun v : (Finset.range n → Fin 2 → unitInterval) => fun a : ℕ × Fin 2 =>
    if ha : a.1 ∈ Finset.range n then v ⟨a.1, ha⟩ a.2 else 0
  have hE : Measurable E := by
    apply measurable_pi_iff.2
    intro a
    by_cases ha : a.1 ∈ Finset.range n
    · have h : Measurable (fun v : Finset.range n → Fin 2 → unitInterval =>
          v ⟨a.1, ha⟩ a.2) := (measurable_pi_apply a.2).comp
        (measurable_pi_apply (X := fun _ : Finset.range n => Fin 2 → unitInterval)
          ⟨a.1, ha⟩)
      simpa only [E, dite_eq_left ha] using h
    · simpa only [E, dite_eq_right ha] using measurable_const (a := (0 : unitInterval))
  have hH : Measurable H := measurable_pi_iff.2 fun i => measurable_lowCount p f i.val
  have hH_factor : H = (H ∘ E) ∘ (fun (u : Noise) (i : Finset.range n) => row i u) := by
    funext u j'
    apply lowCount_congr
    intro i hi
    funext a
    have him : i ∈ Finset.range n := Finset.mem_range.2 (by omega)
    simp only [row, E, dite_eq_left him]
  have hI : IndepFun H (row n) noiseLaw := by
    rw [hH_factor]
    refine (row_indep.indepFun_finset (Finset.range n) {n} (by simp) measurable_row).comp
      (hH.comp hE) (measurable_pi_apply ⟨n, by simp⟩)
  let T := fun z : (Fin (n + 1) → ℕ) × (Fin 2 → unitInterval) =>
    (z.1, chooseStep p f (z.1 j + 1) (z.1 j - 1) (z.1 j) z.2)
  have hT : Measurable T := by
    refine measurable_fst.prodMk (measurable_from_prod_countable_right fun v => ?_)
    exact measurable_chooseStep p f (v j + 1) (v j - 1) (v j)
  have hTm : (fun u => (H u, lowCount p f (n + 1) u)) = T ∘ (fun u => (H u, row n u)) := by
    funext u
    by_cases hb : (u (n, 0) : ℝ) < p
    · by_cases hf : (u (n, 1) : ℝ) < f <;>
        simp [T, H, j, lowCount_succ, chooseStep, row, hb, hf]
    · simp [T, H, j, lowCount_succ, chooseStep, row, hb]
  have hmap := hI.map_prod_eq_prod_map_map hH.aemeasurable (measurable_row n).aemeasurable
  change HasLaw (fun u => (H u, lowCount p f (n + 1) u)) (noiseLaw.map H ⊗ₘ κ) noiseLaw
  refine ⟨(hH.prodMk (measurable_lowCount p f (n + 1))).aemeasurable, ?_⟩
  rw [hTm, ← Measure.map_map hT (hH.prodMk (measurable_row n)), hmap, (row_hasLaw n).map_eq]
  ext s hs
  rw [Measure.map_apply hT hs, Measure.prod_apply (hT hs), Measure.compProd_apply hs]
  congr 1
  funext v
  have hm := map_chooseStep_critical hp hp1 (v j + 1) (v j - 1) (v j)
  change rowLaw (Prod.mk v ⁻¹' (T ⁻¹' s)) = κ v (Prod.mk v ⁻¹' s)
  have hs' : MeasurableSet (Prod.mk v ⁻¹' s) :=
    (measurable_const.prodMk measurable_id : Measurable (Prod.mk v)) hs
  rw [show Prod.mk v ⁻¹' (T ⁻¹' s) =
      chooseStep p f (v j + 1) (v j - 1) (v j) ⁻¹' (Prod.mk v ⁻¹' s) from rfl,
    ← Measure.map_apply (measurable_chooseStep _ _ _ _ _) hs', hm]
  rfl

private lemma walkMax_nonneg (X : ℕ → Noise → ℝ) (n : ℕ) (u : Noise) :
    0 ≤ walkMax X n u := by
  have h0 : walk X 0 u = 0 := by simp [walk]
  rw [← h0]
  exact le_partialSups_of_le (fun k => walk X k u) (Nat.zero_le n)

/- The total walk has negative drift in the sign convention in which deaths are positive. -/
private lemma totalMax_bounded_ae {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∀ᵐ u ∂noiseLaw, ∃ C : ℝ, ∀ n, 0 ≤ walkMax (totalStep p) n u ∧
      walkMax (totalStep p) n u ≤ C := by
  have hLp : MemLp (totalStep p 0) 1 noiseLaw :=
    memLp_of_bounded (a := -1) (b := 1) (ae_of_all _ fun u => by
      simp only [totalStep]
      split <;> norm_num) (totalStep_measurable _ _).aestronglyMeasurable 1
  have h := strong_law_ae_real (totalStep p) (memLp_one_iff_integrable.1 hLp)
    (fun _ _ hij => (totalStep_indep p).indepFun hij)
    (fun j => (totalStep_law hp hp1 j).identDistrib (totalStep_law hp hp1 0))
  rw [totalStep_mean hp hp1] at h
  filter_upwards [h] with u hu
  have hneg : 1 - 2 * p < 0 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually_lt_const hneg)
  refine ⟨walkMax (totalStep p) N u, fun n => ⟨?_, ?_⟩⟩
  · exact walkMax_nonneg _ _ _
  · apply partialSups_le
    intro k _
    by_cases hkn : k ≤ N
    · exact le_partialSups_of_le (fun j => walk (totalStep p) j u) hkn
    · have hq : walk (totalStep p) k u / (k : ℝ) < 0 := hN k (by omega)
      have hneg' := (div_lt_iff₀ (show (0 : ℝ) < k by exact_mod_cast (show 0 < k by omega))).1 hq
      exact le_trans (by linarith) (walkMax_nonneg _ _ _)

private lemma lowStep_normalized {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    let X := fun n u => (Real.sqrt (2 * (1 - p)))⁻¹ *
      lowStep p (criticalFitness p) n u
    (∀ n, Measurable (X n)) ∧ iIndepFun X noiseLaw ∧
      (∀ n, IdentDistrib (X n) (X 0) noiseLaw noiseLaw) ∧
      MemLp (X 0) 2 noiseLaw ∧ noiseLaw[X 0] = 0 ∧ Var[X 0; noiseLaw] = 1 := by
  let X₀ := lowStep p (criticalFitness p)
  let sigma := Real.sqrt (2 * (1 - p))
  have hq : 0 < 2 * (1 - p) := by linarith
  have hsigma : 0 < sigma := Real.sqrt_pos.2 hq
  have hm : ∀ n, Measurable (fun u => sigma⁻¹ * X₀ n u) :=
    fun n => (lowStep_measurable _ _ n).const_mul _
  refine ⟨hm, (lowStep_indep _ _).comp (fun _ x => sigma⁻¹ * x) (fun _ =>
    measurable_id.const_mul _), fun n => ((lowStep_law hp hp1 n).identDistrib
      (lowStep_law hp hp1 0)).comp (measurable_id.const_mul _), ?_, ?_, ?_⟩
  · refine memLp_of_bounded (a := -sigma⁻¹) (b := sigma⁻¹) (ae_of_all _ fun u => ?_)
      (hm 0).aestronglyMeasurable 2
    change sigma⁻¹ * lowStep p (criticalFitness p) 0 u ∈ Set.Icc (-sigma⁻¹) sigma⁻¹
    unfold lowStep
    have hpos : 0 ≤ sigma⁻¹ := by positivity
    split_ifs <;> simp <;> linarith
  · change (∫ u, sigma⁻¹ * X₀ 0 u ∂noiseLaw) = 0
    rw [integral_const_mul, (lowStep_moments hp hp1).1, mul_zero]
  · change Var[fun u => sigma⁻¹ * X₀ 0 u; noiseLaw] = 1
    rw [variance_const_mul, (lowStep_moments hp hp1).2, inv_pow]
    have hs : sigma ^ 2 = 2 * (1 - p) := Real.sq_sqrt hq.le
    rw [hs, inv_mul_cancel₀ hq.ne']

private noncomputable def lilNorm (p : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (4 * (1 - p) * (n : ℝ) * max 1 (Real.log (Real.log (max (n : ℝ) 3))))

private lemma loglog_tendsto :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/- The truncated logarithms give a monotone scale and agree with the required scale eventually. -/
private lemma lilNorm_eventually_eq (p : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      lilNorm p n = Real.sqrt (4 * (1 - p) * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  filter_upwards [loglog_tendsto.eventually_ge_atTop 1, eventually_ge_atTop (3 : ℕ)] with n hn hn3
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  rw [lilNorm, max_eq_left hn3', max_eq_right hn]

private lemma lilNorm_mono {p : ℝ} (hp1 : p < 1) : Monotone (lilNorm p) := by
  intro m n hmn
  have hm : 1 < max (m : ℝ) 3 := (by norm_num : (1 : ℝ) < 3).trans_le (le_max_right _ _)
  have hlog : 0 < Real.log (max (m : ℝ) 3) := Real.log_pos hm
  unfold lilNorm
  gcongr

private lemma lilNorm_tendsto {p : ℝ} (hp1 : p < 1) : Tendsto (lilNorm p) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  apply tendsto_atTop_mono (f := fun n : ℕ => 4 * (1 - p) * (n : ℝ))
  · intro n
    exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  · exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)

private lemma lowWalk_lil_ae {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∀ᵐ u ∂noiseLaw,
      limsup (fun n => walk (lowStep p (criticalFitness p)) n u / lilNorm p n) atTop = 1 ∧
      liminf (fun n => walk (lowStep p (criticalFitness p)) n u / lilNorm p n) atTop = -1 := by
  obtain ⟨hm, hi, hid, hlp, hmean, hv⟩ := lowStep_normalized hp hp1
  have h := MathlibExt.Probability.LawIteratedLogarithmWanted.law_of_the_iterated_logarithm_of_memLp
    _ hm hi hid hlp hmean hv
  filter_upwards [h] with u hu
  have he : (fun n => walk (lowStep p (criticalFitness p)) n u / lilNorm p n) =ᶠ[atTop]
      (fun n => (∑ j ∈ Finset.range n, (Real.sqrt (2 * (1 - p)))⁻¹ *
          lowStep p (criticalFitness p) j u) /
        Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    filter_upwards [lilNorm_eventually_eq p] with n hn
    rw [hn, walk, ← Finset.mul_sum, ← div_eq_inv_mul, div_div, ← Real.sqrt_mul (by positivity)]
    congr 2
    ring
  rwa [limsup_congr he, liminf_congr he]

private lemma bounds_of_limsup_one {s : ℕ → ℝ} (h : limsup s atTop = 1) :
    (∀ a > 1, ∀ᶠ n in atTop, s n < a) ∧ (∀ a < 1, ∃ᶠ n in atTop, a < s n) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop s := by
    by_contra hn
    have he : {a | ∀ᶠ n in atTop, s n ≤ a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      exact fun a ha => hn ⟨a, ha⟩
    rw [limsup_eq, he, Real.sInf_empty] at h
    norm_num at h
  have hl : IsCoboundedUnder (· ≤ ·) atTop s := by
    by_contra hn
    have hb' : ¬ BddBelow {a | ∀ᶠ n in atTop, s n ≤ a} := fun ⟨b, hb⟩ =>
      hn ⟨b, fun a ha => hb ha⟩
    rw [limsup_eq, Real.sInf_of_not_bddBelow hb'] at h
    norm_num at h
  exact ⟨fun a ha => eventually_lt_of_limsup_lt (h ▸ ha) hb,
    fun a ha => frequently_lt_of_lt_limsup hl (h ▸ ha)⟩

private lemma frequently_of_liminf_neg_one {s : ℕ → ℝ} (h : liminf s atTop = -1) :
    ∃ᶠ n in atTop, s n < -(1 / 2 : ℝ) := by
  have hu : IsCoboundedUnder (· ≥ ·) atTop s := by
    by_contra hn
    have hb : ¬ BddAbove {a | ∀ᶠ n in atTop, a ≤ s n} := fun ⟨b, hb⟩ =>
      hn ⟨b, fun a ha => hb ha⟩
    rw [liminf_eq, Real.sSup_of_not_bddAbove hb] at h
    norm_num at h
  exact frequently_lt_of_liminf_lt hu (by rw [h]; norm_num)

private lemma totalMax_div_tendsto (p : ℝ) (u : Noise) {d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) (hb : ∃ C : ℝ, ∀ n, 0 ≤ walkMax (totalStep p) n u ∧
      walkMax (totalStep p) n u ≤ C) :
    Tendsto (fun n => walkMax (totalStep p) n u / d n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  refine squeeze_zero' ?_ ?_ (hd.const_div_atTop C)
  · filter_upwards [hd.eventually_ge_atTop 0] with n hn
    exact div_nonneg (hC n).1 hn
  · filter_upwards [hd.eventually_ge_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (hC n).2 hn

private lemma fitLoss_limsup_ae {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∀ᵐ u ∂noiseLaw,
      limsup (fun n => fitLoss p n u /
        Real.sqrt (4 * (1 - p) * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 := by
  filter_upwards [lowWalk_lil_ae hp hp1, totalMax_bounded_ae hp hp1] with u hwalk hb
  let d := lilNorm p
  let S := fun n => walk (lowStep p (criticalFitness p)) n u
  let M := fun n => walkMax (lowStep p (criticalFitness p)) n u
  have hd := lilNorm_tendsto hp1
  obtain ⟨hupper, hlower⟩ := bounds_of_limsup_one hwalk.1
  have hmaxUpper (a : ℝ) (ha : 1 < a) : ∀ᶠ n in atTop, M n / d n ≤ a := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hupper a ha)
    filter_upwards [hd.eventually_gt_atTop 0,
      (hd.const_div_atTop (M N)).eventually_lt_const (show 0 < a by linarith)] with n hn hsmall
    apply (div_le_iff₀ hn).2
    apply partialSups_le
    intro k hk
    by_cases hkn : k ≤ N
    · exact (le_partialSups_of_le S hkn).trans ((div_lt_iff₀ hn).1 hsmall).le
    · have hdk : 0 < d k := by
        unfold d lilNorm
        have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        exact Real.sqrt_pos.2 (mul_pos (by positivity)
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
      exact ((div_lt_iff₀ hdk).1 (hN k (by omega))).le.trans
        (mul_le_mul_of_nonneg_left (lilNorm_mono hp1 hk) (by linarith))
  have hdiff : Tendsto (fun n => walkMax (totalStep p) n u / d n) atTop (𝓝 0) :=
    totalMax_div_tendsto p u hd hb
  have he : (fun n => fitLoss p n u /
      Real.sqrt (4 * (1 - p) * (n : ℝ) * Real.log (Real.log (n : ℝ)))) =ᶠ[atTop]
      (fun n => M n / d n - walkMax (totalStep p) n u / d n) := by
    filter_upwards [lilNorm_eventually_eq p] with n hn
    rw [← hn, fitLoss_eq, sub_div]
  rw [limsup_congr he]
  let F := fun n => M n / d n - walkMax (totalStep p) n u / d n
  have hU (a : ℝ) (ha : 1 < a) : ∀ᶠ n in atTop, F n ≤ a := by
    filter_upwards [hmaxUpper a ha] with n hn
    have hnon : 0 ≤ walkMax (totalStep p) n u / d n :=
      div_nonneg (walkMax_nonneg (totalStep p) n u) (Real.sqrt_nonneg _)
    dsimp only [F]
    linarith
  have hL (a : ℝ) (ha : a < 1) : ∃ᶠ n in atTop, a ≤ F n := by
    apply (hlower ((a + 1) / 2) (by linarith)).and_eventually
      ((hdiff.eventually_lt_const (show 0 < (1 - a) / 2 by linarith)).and
        (hd.eventually_gt_atTop 0)) |>.mono
    rintro n ⟨hn, hdiffn, hdn⟩
    have hle : S n / d n ≤ M n / d n :=
      div_le_div_of_nonneg_right (le_partialSups_of_le S le_rfl) hdn.le
    dsimp only [F]
    linarith
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (hL 0 zero_lt_one))
      (hU (1 + ε) (by linarith))
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hh := le_limsup_of_frequently_le (hL (1 - ε) (by linarith))
      (isBoundedUnder_of_eventually_le (hU 2 (by norm_num)))
    linarith

/- New maxima return the reflected process to zero. Negative excursions force it up through
every finite level. -/
private lemma ae_lowCount_recurrence {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∀ᵐ u ∂noiseLaw, ∀ k N : ℕ, ∃ n ≥ N, lowCount p (criticalFitness p) n u = k := by
  filter_upwards [lowWalk_lil_ae hp hp1] with u hu
  let X := lowStep p (criticalFitness p)
  let S := fun n => walk X n u
  let M := fun n => walkMax X n u
  let L := fun n => lowCount p (criticalFitness p) n u
  have hd := lilNorm_tendsto hp1
  have hpos (c : ℝ) : ∃ᶠ n in atTop, c < S n := by
    apply (((bounds_of_limsup_one hu.1).2 (1 / 2) (by norm_num)).and_eventually
      (hd.eventually_gt_atTop (max 0 (2 * c)))).mono
    rintro n ⟨h, hn⟩
    have h0 := (le_max_left 0 (2 * c)).trans_lt hn
    have hc := (le_max_right 0 (2 * c)).trans_lt hn
    have h' := (lt_div_iff₀ h0).1 h
    linarith
  have hneg (c : ℝ) : ∃ᶠ n in atTop, S n < c := by
    apply ((frequently_of_liminf_neg_one hu.2).and_eventually
      (hd.eventually_gt_atTop (max 0 (-2 * c)))).mono
    rintro n ⟨h, hn⟩
    have h0 := (le_max_left 0 (-2 * c)).trans_lt hn
    have hc := (le_max_right 0 (-2 * c)).trans_lt hn
    have h' := (div_lt_iff₀ h0).1 h
    linarith
  intro k N
  obtain ⟨m, hm, hm'⟩ := frequently_atTop.1 (hpos (M N)) N
  obtain ⟨j, hjm, hj⟩ := exists_partialSups_eq S m
  have hjN : N ≤ j := by
    by_contra! h
    have h₁ : S j ≤ M N := le_partialSups_of_le S h.le
    have h₂ : S m ≤ M m := le_partialSups_of_le S le_rfl
    change M m = S j at hj
    linarith
  have hLj : L j = 0 := by
    have h₁ : M j ≤ M m := partialSups_monotone S hjm
    have h₂ : S j ≤ M j := le_partialSups_of_le S le_rfl
    have h₃ : (L j : ℝ) = M j - S j := cast_lowCount _ _ _ _
    change M m = S j at hj
    have hz : (L j : ℝ) = 0 := by linarith
    exact_mod_cast hz
  obtain ⟨m', hjm', hm'⟩ := frequently_atTop.1 (hneg (-(k : ℝ))) j
  have hLm' : k ≤ L m' := by
    have h₁ : (L m' : ℝ) = M m' - S m' := cast_lowCount _ _ _ _
    have h₂ : 0 ≤ M m' := walkMax_nonneg X m' u
    have h₃ : (k : ℝ) ≤ L m' := by linarith
    exact_mod_cast h₃
  have hstep (i : ℕ) : L (i + 1) ≤ L i + 1 := by
    dsimp only [L]
    rw [lowCount_succ]
    split_ifs <;> omega
  have hhit (m : ℕ) (hjm : j ≤ m) (hk : k ≤ L m) : ∃ n ≥ j, L n = k := by
    induction m, hjm using Nat.le_induction with
    | base => exact ⟨j, le_rfl, by omega⟩
    | succ i hi ih =>
      by_cases hki : k ≤ L i
      · exact ih hki
      · exact ⟨i + 1, by omega, by have := hstep i; omega⟩
  obtain ⟨n, hn, hkn⟩ := hhit m' hjm' hLm'
  exact ⟨n, hjN.trans hn, hkn⟩

open MathlibExt.Probability.DonskerWanted
private noncomputable def pathSup (g : C(unitInterval, ℝ)) : ℝ := ⨆ t, g t

private lemma bdd_path (g : C(unitInterval, ℝ)) : BddAbove (Set.range g) :=
  (isCompact_range g.continuous).bddAbove

private lemma continuous_pathSup : Continuous pathSup := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro g h
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  apply abs_sub_le_iff.2
  constructor
  · apply sub_le_iff_le_add.2
    refine ciSup_le fun t => ?_
    have ht := ContinuousMap.dist_apply_le_dist (f := g) (g := h) t
    rw [Real.dist_eq] at ht
    have hl : h t ≤ pathSup h := le_ciSup (bdd_path h) t
    have hle := (le_abs_self _).trans ht
    linarith
  · apply sub_le_iff_le_add.2
    refine ciSup_le fun t => ?_
    have ht := ContinuousMap.dist_apply_le_dist (f := h) (g := g) t
    rw [dist_comm h g, Real.dist_eq] at ht
    have hl : g t ≤ pathSup g := le_ciSup (bdd_path g) t
    have hle := (le_abs_self _).trans ht
    linarith

/- Each interpolating segment is bounded by its endpoints, and each vertex is attained. -/
private lemma pathSup_donsker (X : ℕ → Noise → ℝ) (u : Noise) (n : ℕ) :
    pathSup (donskerProcess n X u) = walkMax X n u / Real.sqrt (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [pathSup, donskerProcess, walkMax, walk]
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hd := Real.sqrt_pos.2 hn0
  apply le_antisymm
  · refine ciSup_le fun t => ?_
    rw [donskerProcess_apply_eq _ _ _ _ hn]
    apply (div_le_div_iff_of_pos_right hd).2
    let m := Nat.floor ((n : ℝ) * t.val)
    have hm : m ≤ n := by
      apply Nat.le_of_lt_succ
      apply (Nat.floor_lt (mul_nonneg hn0.le t.property.1)).2
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left t.property.2 hn0.le]
    have hle : walk X m u ≤ walkMax X n u := le_partialSups_of_le (fun k => walk X k u) hm
    change walk X m u + (if m < n then X m u * ((n : ℝ) * t.val - m) else 0) ≤ _
    split
    · rename_i hmn
      have hle' : walk X (m + 1) u ≤ walkMax X n u := le_partialSups_of_le (fun k => walk X k u) hmn
      rw [walk_succ] at hle'
      have h0 : 0 ≤ (n : ℝ) * t.val - m :=
        sub_nonneg.2 (Nat.floor_le (mul_nonneg hn0.le t.property.1))
      have h1 : (n : ℝ) * t.val - m ≤ 1 := by
        have := Nat.lt_floor_add_one ((n : ℝ) * t.val)
        linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1),
        mul_nonneg (sub_nonneg.2 hle') h0]
    · simpa using hle
  · obtain ⟨k, hk, hk'⟩ := exists_partialSups_eq (fun m => walk X m u) n
    let t : unitInterval := ⟨(k : ℝ) / n, by
      exact ⟨by positivity, (div_le_one₀ hn0).2 (by exact_mod_cast hk)⟩⟩
    have htk : (n : ℝ) * t.val = k := by
      change (n : ℝ) * ((k : ℝ) / n) = k
      field_simp
    have ht := le_ciSup (bdd_path (donskerProcess n X u)) t
    rw [donskerProcess_apply_eq _ _ _ _ hn, htk, Nat.floor_natCast, sub_self, mul_zero,
      ite_self, add_zero] at ht
    change walkMax X n u = walk X k u at hk'
    rwa [hk']

private lemma walkMax_scale (X : ℕ → Noise → ℝ) (u : Noise) (n : ℕ) {c : ℝ}
    (hc : 0 ≤ c) :
    walkMax (fun i v => c * X i v) n u = c * walkMax X n u := by
  have hsum (j : ℕ) : walk (fun i v => c * X i v) j u = c * walk X j u := by
    simp [walk, Finset.mul_sum]
  apply le_antisymm
  · apply partialSups_le
    intro j hj
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (le_partialSups_of_le (fun k => walk X k u) hj) hc
  · obtain ⟨j, hj, he⟩ := exists_partialSups_eq (fun k => walk X k u) n
    change walkMax X n u = walk X j u at he
    rw [he, ← hsum]
    exact le_partialSups_of_le (fun k => walk (fun i v => c * X i v) k u) hj

private lemma brownian_pathSup_map {P : Measure (ℝ≥0 → ℝ)} {B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) {Y : (ℝ≥0 → ℝ) → C(unitInterval, ℝ)}
    (hY : ∀ᵐ ω ∂P, ∀ t : unitInterval, Y ω t = B (iccToNNReal t) ω) :
    P.map (pathSup ∘ Y) = (gaussianReal 0 1).map (fun x : ℝ => |x|) := by
  let g : unitInterval → Set.Icc (0 : ℝ≥0) 1 := fun t => ⟨iccToNNReal t, by
    exact ⟨by positivity, t.property.2⟩⟩
  have hg : Function.Surjective g := by
    intro t
    refine ⟨⟨(t.val : ℝ), t.val.property, t.property.2⟩, ?_⟩
    apply Subtype.ext
    apply NNReal.eq
    rfl
  calc
    _ = P.map (fun ω => ⨆ t : Set.Icc (0 : ℝ≥0) 1, B t ω) := by
      apply Measure.map_congr
      filter_upwards [hY] with ω hω
      change (⨆ t, Y ω t) = _
      simp_rw [hω]
      unfold iSup
      congr 1
      exact hg.range_comp (fun t : Set.Icc (0 : ℝ≥0) 1 => B t ω)
    _ = P.map (fun ω => |B 1 ω|) :=
      MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.map_iSup_eq_map_abs
        hB hBm hBc (by norm_num)
    _ = _ := by
      have h1 : HasLaw (B 1) (gaussianReal 0 1) P := by
        simpa using hB.hasLaw_eval 1
      rw [show (fun ω => |B 1 ω|) = (fun x : ℝ => |x|) ∘ B 1 from rfl,
        ← Measure.map_map continuous_abs.measurable (hBm 1), h1.map_eq]

private lemma measurable_walkMax (X : ℕ → Noise → ℝ) (hX : ∀ n, Measurable (X n))
    (n : ℕ) : Measurable (walkMax X n) := by
  have hS (k : ℕ) : Measurable (walk X k) :=
    Finset.measurable_sum _ (fun i _ => hX i)
  induction n with
  | zero =>
    have h : walkMax X 0 = walk X 0 := funext fun u => partialSups_zero _
    exact h ▸ hS 0
  | succ n ih =>
    have h : walkMax X (n + 1) = fun u => max (walkMax X n u) (walk X (n + 1) u) :=
      funext fun u => partialSups_succ _ n
    rw [h]
    exact ih.max (hS _)

private lemma fitLoss_distribution {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    TendstoInDistribution
      (fun n u => fitLoss p n u / Real.sqrt (2 * (1 - p) * (n : ℝ)))
      atTop (fun x : ℝ => |x|) (fun _ => noiseLaw) (gaussianReal 0 1) := by
  obtain ⟨P, hpre⟩ := exists_isPreBrownianReal_eval
  let := hpre.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hBm, hBc, _, hB⟩ :=
    hpre.exists_isBrownianReal_modification (fun t => measurable_pi_apply t)
  obtain ⟨hm, hi, hid, hlp, hmean, hv⟩ := lowStep_normalized hp hp1
  obtain ⟨Y, hY, hD⟩ := donsker_invariance_principle _ hm hi hid
    (hlp.integrable one_le_two) hlp hmean hv B hB
  have hM := hD.continuous_comp continuous_pathSup
  let X := lowStep p (criticalFitness p)
  let T := totalStep p
  let d := fun n : ℕ => Real.sqrt (2 * (1 - p) * (n : ℝ))
  have hd : Tendsto d atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have hMeq (n : ℕ) (u : Noise) :
      pathSup (donskerProcess n (fun i v => (Real.sqrt (2 * (1 - p)))⁻¹ * X i v) u) =
        walkMax X n u / d n := by
    rw [pathSup_donsker, walkMax_scale _ _ _ (by positivity), ← div_eq_inv_mul, div_div,
      ← Real.sqrt_mul (by positivity)]
  have hMm : TendstoInDistribution (fun n u => walkMax X n u / d n)
      atTop (fun x : ℝ => |x|) (fun _ => noiseLaw) (gaussianReal 0 1) := by
    have hM' := hM.congr (fun n => ae_of_all _ (hMeq n)) (ae_of_all _ fun _ => rfl)
    have ha : AEMeasurable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
      continuous_abs.measurable.aemeasurable
    have hZ : (P.map (pathSup ∘ Y)).toProbabilityMeasure =
        ((gaussianReal 0 1).map (fun x : ℝ => |x|)).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [Measure.coe_toProbabilityMeasure] using
        brownian_pathSup_map hB hBm hBc hY
    refine ⟨hM'.forall_aemeasurable, ha, ?_⟩
    rw [← hZ]
    exact hM'.tendsto
  have hT (n : ℕ) : Measurable (fun u => walkMax T n u / d n) :=
    (measurable_walkMax T (totalStep_measurable p) n).div_const _
  have hvanish : TendstoInMeasure noiseLaw (fun n u => walkMax T n u / d n)
      atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hT n).aestronglyMeasurable)
    filter_upwards [totalMax_bounded_ae hp hp1] with u hu
    exact totalMax_div_tendsto p u hd hu
  have hF := hMm.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.1 - z.2) (continuous_fst.sub continuous_snd) hvanish
    (fun n => (hT n).aemeasurable)
  refine hF.congr (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun x => sub_zero |x|)
  change walkMax X n u / d n - walkMax T n u / d n = fitLoss p n u / d n
  rw [fitLoss_eq, sub_div]

end Helpers

/-- **Critical-fitness law of the iterated logarithm for the GMS model.**
Start with no species, as assumed throughout Section 1 of the source. At each step a birth
occurs with probability `p`, otherwise the least fit living species dies; empty populations
stay empty. All newborn fitnesses are independent uniform `[0,1]`, independent of the
birth/death decisions, as realized by `noiseLaw`. Assume `1/2 < p < 1`, so `q = 1 - p > 0`
and `f_c = q / p` lies in `(0,1)`.

At `f_c`, (1) the almost-sure limsup of `(Bₙ - Rₙ) / √(4qn log log n)` is `1`;
(2) `(Bₙ - Rₙ) / √(2qn)` converges in distribution to the absolute value of a standard
normal variable; (3) the low-population process is a recurrent Markov chain, and every
species born below `f_c` eventually dies almost surely. The Markov property specifies the
conditional law given the whole finite past; recurrence states infinitely many visits to
every state, in particular zero. Extinction means permanent absence after a finite time.
Real logarithms, square roots and division are totalized at small indices, which do not
affect the limits along `atTop`.

Source: I. Ben-Ari, A. Matzavinos and A. Roitershtein, "On a species survival model",
arXiv:1006.2585v1, Section 1, Theorem 1 and Section 2, Lemma 1,
https://doi.org/10.48550/arXiv.1006.2585.
Published in Electronic Communications in Probability 16 (2011), 226–233,
https://doi.org/10.1214/ecp.v16-1625. -/
public theorem criticalFitness_lil (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    (∀ᵐ u ∂noiseLaw,
      limsup (fun n : ℕ => fitLoss p n u /
        Real.sqrt (4 * (1 - p) * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1) ∧
    TendstoInDistribution
      (fun n u => fitLoss p n u / Real.sqrt (2 * (1 - p) * (n : ℝ)))
      atTop (fun x : ℝ => |x|) (fun _ => noiseLaw) (gaussianReal 0 1) ∧
    (IsMarkovKernel (lowKernel p) ∧
      (∀ n : ℕ, HasCondDistrib (lowCount p (criticalFitness p) (n + 1))
        (fun u => fun i : Fin (n + 1) => lowCount p (criticalFitness p) i.val u)
        ((lowKernel p).comap
          (fun h : Fin (n + 1) → ℕ => h ⟨n, Nat.lt_succ_self n⟩)
          (measurable_pi_apply (X := fun _ : Fin (n + 1) => ℕ) ⟨n, Nat.lt_succ_self n⟩))
        noiseLaw) ∧
      (∀ᵐ u ∂noiseLaw, ∀ k N : ℕ, ∃ n ≥ N, lowCount p (criticalFitness p) n u = k) ∧
      (∀ᵐ u ∂noiseLaw, ∀ i : ℕ,
        (u (i, 0) : ℝ) < p → (u (i, 1) : ℝ) < criticalFitness p →
        ∃ N ≥ i + 1, ∀ n ≥ N, i ∉ population p u n))
    := by
  refine ⟨fitLoss_limsup_ae hp hp1, fitLoss_distribution hp hp1, lowKernel_markov hp hp1,
    condDistrib_lowCount hp hp1, ae_lowCount_recurrence hp hp1, ?_⟩
  filter_upwards [ae_lowCount_recurrence hp hp1] with u hu i _ hfit
  exact extinction_of_zero p (criticalFitness p) u (hu 0) i hfit

end WantedExt.Biology.CriticalFitnessLILWanted
