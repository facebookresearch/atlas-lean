/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import Mathlib.NumberTheory.Harmonic.Defs
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import MathlibExt.Probability.Statistics.WaldInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matthews bounds for finite Markov cover times

For a set of targets, compare its cover time with that for each single deletion. On a path
visiting every target, only deleting the last discovered target can save time. In an irreducible chain with
at least two targets, the sum of the expected savings is harmonic off the target set;
its range is controlled by pairwise mean hitting times.
The starting state counts as visited at time zero. No reversibility or aperiodicity is needed.
-/

noncomputable section

namespace MathlibExt.Probability.FiniteMarkovChain.Matthews

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.MarkovChainPath (shiftPath)
open scoped ENNReal

variable {M : ℕ}
local notation "S" => Fin (M + 1)
local notation "law[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
private abbrev hit (a : S) (w : ℕ → S) := hittingAfter (fun n (v : ℕ → S) ↦ v n) {a} 0 w

/-- **First time every target has been visited.** Take the maximum of the individual first
entry times, including time zero. The empty set is covered at zero; a missed target gives
infinite cover time.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed.,
[§11.1–11.2, pp. 150–151](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
@[expose] public def coverTime (A : Finset S) (w : ℕ → S) : ℕ∞ :=
  A.sup fun a ↦ (show ℕ∞ from hittingAfter (fun n (v : ℕ → S) ↦ v n) {a} 0 w)

/-- **Mean cover time from a specified state.** Integrate the actual pathwise cover time
against the canonical finite-chain path law; infinite expectations are not truncated.

Source: Levin and Peres,
[§11.1, p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
@[expose] public def meanCover (P : StochasticMatrix M) (A : Finset S) (x : S) : ℝ≥0∞ :=
  ∫⁻ w, (coverTime A w : ℝ≥0∞) ∂law[P, x]

private abbrev C (P : StochasticMatrix M) (A : Finset S) (x : S) := (meanCover P A x).toReal
private abbrev reachable (P : StochasticMatrix M) := ∀ x y, ∃ n : ℕ, 0 < (P.toMatrix ^ n) x y
private abbrev missing (A : Finset S) (n : ℕ) := {w : ℕ → S | (n : ℕ∞) < coverTime A w}
private lemma missing_iff {A : Finset S} {n : ℕ} {w : ℕ → S} :
    w ∈ missing A n ↔ ∃ a ∈ A, ∀ j ≤ n, w j ≠ a := by
  refine (Finset.lt_sup_iff (α := ℕ∞) (s := A) (a := (n : ℕ∞))
    (f := fun a ↦ (show ℕ∞ from hit a w))).trans ?_
  apply exists_congr; intro a
  apply and_congr_right; intro _; change ((n:WithTop ℕ) < hit a w) ↔ _
  simpa only [hit, Set.mem_singleton_iff] using lt_hittingAfter_coord_iff ({a} : Set S) w n
/-- **Covering a target set by a deadline.** A path covers all targets by time $n$ exactly
when every target occurs at some index at most $n$, with the starting index included. No
transition law or reachability assumption is required.

Source: Levin and Peres, [§11.1, p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166),
for the pathwise definition of covering. -/
public theorem coverTime_le_iff (A : Finset S) (w : ℕ → S) (n : ℕ) :
    coverTime A w ≤ n ↔ ∀ a ∈ A, ∃ j ≤ n, w j = a := by
  classical
  rw [← not_lt]
  change w ∉ missing A n ↔ _
  simp only [missing_iff, not_exists, not_and, not_forall, not_not, exists_prop]

private lemma meas_miss (A : Finset S) (n : ℕ) : MeasurableSet (missing A n) := by
  have e : missing A n = ⋃ a ∈ A, {w : ℕ → S | (n:WithTop ℕ) < hit a w} := by
    ext w; rw [missing_iff]; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    apply exists_congr; intro a; apply and_congr_right; intro _
    simpa only [hit, Set.mem_singleton_iff] using (lt_hittingAfter_coord_iff ({a} : Set S) w n).symm
  rw [e]; exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_lt_hittingAfter_coord {a} n
private lemma series (P : StochasticMatrix M) (A : Finset S) (x : S) :
    meanCover P A x = ∑' n, law[P, x] (missing A n) := lintegral_enat_eq_tsum _ (meas_miss A)
/-- **A singleton cover is a first-entry expectation.** The expected time to cover one target
is its mean first hitting time, also when that target is unreachable and the mean is infinite.

Source: Levin and Peres, [§11.1–11.2, p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166),
for first entry and the cover-time convention, including time zero. -/
public theorem meanCover_singleton (P : StochasticMatrix M) (x a : S) :
    meanCover P {a} x = ∫⁻ w, ENat.toENNReal
      (hittingAfter (fun n (v : ℕ → S) ↦ v n) {a} 0 w) ∂law[P, x] := by
  apply lintegral_congr; intro w
  exact congrArg ENat.toENNReal (Finset.sup_singleton (f := fun a ↦ (show ℕ∞ from hit a w)))
private lemma hit_pos {P : StochasticMatrix M} (irr : reachable P) (x a : S) :
    0 < law[P, x] {w | hit a w < ⊤} := by
  obtain ⟨n, hn⟩ := irr x a
  have e := measureReal_eval_eq_matPow P n x a; rw [StochasticMatrix.matPow_eq_pow] at e
  have pos : 0 < law[P, x] {w | w n = a} := by
    by_contra! z; rw [nonpos_iff_eq_zero.mp z, ENNReal.toReal_zero] at e; linarith
  exact pos.trans_le (measure_mono fun w hw ↦ (hittingAfter_coord_lt_top_iff {a} w).mpr ⟨n, hw⟩)

private lemma finite_one {P : StochasticMatrix M} (irr : reachable P) (x a : S) :
    meanCover P {a} x < ∞ := by
  obtain ⟨_, _, _, _, _, _, e⟩ := exists_measure_lt_hittingAfter_le_pow P {a}
    (fun y _ ↦ hit_pos irr y a)
  rw [meanCover_singleton]; exact e x
private lemma finite_mean {P : StochasticMatrix M} (irr : reachable P) (A : Finset S) (x : S) :
    meanCover P A x < ∞ := by
  classical
  rw [series]; refine lt_of_le_of_lt (tsum_le_tsum (g := fun n ↦ ∑ a ∈ A, law[P, x] (missing {a} n))
    (fun n ↦ ?_)) ?_
  · have e : missing A n = ⋃ a ∈ A, missing {a} n := by
      ext; simp only [Set.mem_iUnion, missing_iff, mem_singleton]; simp
    rw [e]; exact measure_biUnion_finset_le _ _
  · rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    simp_rw [← series]; exact ENNReal.sum_lt_top.mpr (fun a _ ↦ finite_one irr x a)
private lemma real_series (P : StochasticMatrix M) (A : Finset S) (x : S) :
    C P A x = ∑' n, law[P, x].real (missing A n) := by
  change (meanCover P A x).toReal = _
  rw [series]; exact ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top (law[P, x]) (missing A n))
private lemma summable {P : StochasticMatrix M} (irr : reachable P) (A : Finset S) (x : S) :
    Summable fun n ↦ law[P, x].real (missing A n) :=
  ENNReal.summable_toReal ((series P A x) ▸ (finite_mean irr A x).ne)
private lemma erase_start (P : StochasticMatrix M) (A : Finset S) (x : S) :
    C P (A.erase x) x = C P A x := by
  rw [real_series, real_series]; apply tsum_congr; intro n; apply congrArg ENNReal.toReal
  apply measure_congr_of_eval_zero; intro w h0; simp only [missing_iff, mem_erase]; constructor
  · rintro ⟨a, ⟨_, aA⟩, h⟩; exact ⟨a, aA, h⟩
  · rintro ⟨a, aA, h⟩; exact ⟨a, ⟨by have z := h 0 (Nat.zero_le _); rwa [h0, ne_comm] at z, aA⟩, h⟩
private lemma outside_step {P : StochasticMatrix M} (irr : reachable P) {A : Finset S}
    (non : A.Nonempty) {x : S} (out : x ∉ A) :
    C P A x = 1 + ∑ y, P.prob x y * C P A y := by
  have z : law[P, x].real (missing A 0) = 1 := by
    obtain ⟨a, aA⟩ := non
    rw [measureReal_def, measure_congr_of_eval_zero P x (F := Set.univ) (fun w hw ↦ ?_),
      measure_univ, ENNReal.toReal_one]
    rw [missing_iff]; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨a, aA,
      fun j hj ↦ by rw [Nat.le_zero.mp hj, hw]; exact fun h ↦ out (h ▸ aA)⟩⟩
  have step n : law[P, x].real (missing A (n + 1)) =
      ∑ y, P.prob x y * law[P, y].real (missing A n) := by
    have E : ∀ w : ℕ → S, w 0 = x →
        (w ∈ missing A (n + 1) ↔ shiftPath 1 w ∈ missing A n) := by
      intro w hw; simp only [missing_iff]
      apply exists_congr; intro a; apply and_congr_right; intro aA
      constructor
      · intro h j hj; exact h (1 + j) (by omega)
      · intro h j hj; cases j with
        | zero => rw [hw]; exact fun eq ↦ out (eq ▸ aA)
        | succ j => simpa only [shiftPath, Nat.add_comm 1 j] using h j (by omega)
    rw [measureReal_def, measure_congr_of_eval_zero P x (F := shiftPath 1 ⁻¹' missing A n) E,
      measureReal_preimage_shiftPath_one P x (meas_miss A n)]; rfl
  rw [real_series, (summable irr A x).tsum_eq_zero_add, z]; congr 1; simp_rw [step]
  rw [Summable.tsum_finsetSum (fun y _ ↦ (summable irr A y).mul_left (P.prob x y))]
  simp_rw [tsum_mul_left, ← real_series]

private lemma empty_mean (P : StochasticMatrix M) (x : S) : C P ∅ x = 0 := by
  rw [real_series]; have e (n : ℕ) : missing (∅ : Finset S) n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr; intro w h
    obtain ⟨_, bad, _⟩ := missing_iff.mp h; simp at bad
  simp [e]

/-- **First-step cover equations on the canonical path law.** A singleton cover time is
the ordinary hitting time. From $x$, delete $x$ from the outstanding targets immediately;
if none remain the cost is zero, otherwise pay one step and average the remaining mean
cover time from the next state. Every mean appearing here is finite under irreducibility.

Source: derived here from the cover-time convention in Levin and Peres,
[§11.1, (11.1)–(11.2), p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166),
using the canonical one-step path law. -/
public theorem cover_equations (P : StochasticMatrix M)
    (irr : ∀ x y, ∃ n : ℕ, 0 < (P.toMatrix ^ n) x y)
    (A : Finset S) (x : S) :
    meanCover P A x < ⊤ ∧ (∀ y : S, meanCover P {y} x = ∫⁻ w, ENat.toENNReal
      (hittingAfter (fun n (v : ℕ → S) ↦ v n) {y} 0 w) ∂law[P, x]) ∧
      (meanCover P A x).toReal = if A.erase x = ∅ then 0 else
        1+∑ y, P.prob x y * (meanCover P (A.erase x) y).toReal := by
  refine ⟨finite_mean irr A x, meanCover_singleton P x, ?_⟩
  change C P A x = _; rw [← erase_start P A x]; split_ifs with e
  · rw [e]; exact empty_mean P x
  · exact outside_step irr (nonempty_iff_ne_empty.mpr e) (notMem_erase _ _)

/-- **Total saving from deleting one possible target.** When the original mean is finite, sum the
decreases in mean cover time upon dropping each target. On a path visiting every target,
only deleting the last discovered target can save time. The definition uses real projections:
if the original mean is infinite,
its projection is zero, and this expression need not be nonnegative or represent a saving.

Source: derived here from the last-target argument of Levin and Peres,
[§11.2, Theorem 11.2, (11.3), p. 151](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=167),
after P. Matthews, *Covering problems for Markov chains*, Ann. Probab. 16 (1988), 1215–1228. -/
@[expose] public def deletionSaving (P : StochasticMatrix M) (A : Finset S) (x : S) : ℝ :=
  A.card * (meanCover P A x).toReal - ∑ a ∈ A, (meanCover P (A.erase a) x).toReal

private lemma save_inside (P : StochasticMatrix M) {A : Finset S} {x : S} (hx : x ∈ A) :
    deletionSaving P A x = deletionSaving P (A.erase x) x := by
  have sum := sum_erase_add A (fun a ↦ C P (A.erase a) x) hx
  have erase a (_ : a ∈ A.erase x) : C P (A.erase a) x = C P ((A.erase x).erase a) x := by
    rw [← erase_start P (A.erase a) x, Finset.erase_right_comm]
  rw [sum_congr rfl erase] at sum
  have nc : ((A.erase x).card : ℝ) + 1 = A.card := by exact_mod_cast card_erase_add_one hx
  unfold deletionSaving
  change (A.card : ℝ) * C P A x - _ = ((A.erase x).card : ℝ) * C P (A.erase x) x - _
  rw [← nc, ← erase_start P A x]; linarith only [sum]

private lemma save_step {P : StochasticMatrix M} (irr : reachable P) {A : Finset S}
    (size : 2 ≤ A.card) {x : S} (out : x ∉ A) :
    deletionSaving P A x = ∑ y, P.prob x y * deletionSaving P A y := by
  have non := card_pos.mp (show 0 < A.card by omega)
  have eq a (ha : a ∈ A) : C P (A.erase a) x = 1 + ∑ y, P.prob x y * C P (A.erase a) y := by
    apply outside_step irr
    · apply card_pos.mp; rw [card_erase_of_mem ha]; omega
    · exact fun h ↦ out (mem_of_mem_erase h)
  unfold deletionSaving; change (A.card : ℝ) * C P A x - ∑ a ∈ A, C P (A.erase a) x = _
  rw [outside_step irr non out, sum_congr rfl eq, sum_add_distrib, sum_const,
    nsmul_eq_mul, mul_one, sum_comm]
  simp_rw [mul_sub, Finset.mul_sum]
  rw [sum_sub_distrib, mul_add, mul_one, Finset.mul_sum]; simp only [C, mul_left_comm]; ring

/-- **Entrance law of the final waiting-time saving.** In an irreducible chain with
at least two targets, the sum of deletion savings is the harmonic extension of its
values at the targets. More precisely,
enter $A$ at $a$ with its actual first-entry probability and continue with the saving for
$A\setminus\{a\}$ from $a$. For two targets the boundary values are the two directional mean
hitting times, which need not agree. Paths may leave $A$ between visits.

Source: consequence proved here from the last-target decomposition of Levin and Peres,
[§11.2, (11.3), pp. 151–152](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=167)
and the Dirichlet characterization of the entrance law. -/
public theorem deletion_entrance (P : StochasticMatrix M)
    (irr : ∀ x y, ∃ n : ℕ, 0 < (P.toMatrix ^ n) x y)
    (A : Finset S) (size : 2 ≤ A.card) (x : S) :
    deletionSaving P A x = ∑ a ∈ A, law[P, x].real {w | ∃ n : ℕ,
      hittingAfter (fun j (v : ℕ → S) ↦ v j) (A : Set S) 0 w = n ∧ w n = a}
        * deletionSaving P (A.erase a) a := by
  let E (a : S) (y : S) := law[P, y].real {w | ∃ n : ℕ,
    hittingAfter (fun j (v : ℕ → S) ↦ v j) (A : Set S) 0 w = n ∧ w n = a}
  let val (a : S) := deletionSaving P (A.erase a) a
  let g y := ∑ a ∈ A, E a y * val a
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < A.card by omega)
  have ae := ae_hittingAfter_lt_top P (A : Set S)
    (fun y _ ↦ (hit_pos irr y z).trans_le (measure_mono (fun w hw ↦ by
    obtain ⟨n, hn⟩ := (hittingAfter_coord_lt_top_iff {z} w).mp hw
    exact (hittingAfter_coord_lt_top_iff (A : Set S) w).mpr
      ⟨n, by change w n ∈ A; rw [show w n = z from hn]; exact hz⟩)))
  have kernel (a) (ha : a ∈ A) := measure_hittingAfter_mem_unique
    P (A : Set S) ({a} : Set S) (Set.singleton_subset_iff.mpr ha) ae
  have eh a (ha : a ∈ A) y (hy : y ∉ A) : E a y = ∑ t, P.prob y t * E a t := (kernel a ha).1 y hy
  have eb a (ha : a ∈ A) y (hy : y ∈ A) : E a y = ({a} : Set S).indicator (fun _ ↦ (1 : ℝ)) y :=
    (kernel a ha).2.1 y hy
  have harm y (hy : y ∉ A) : g y = ∑ t, P.prob y t * g t := by
    unfold g; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro a ha
    rw [eh a ha y hy, sum_mul]; apply sum_congr rfl; intro t _; ring
  have bd a (ha : a ∈ A) : g a = val a := by
    unfold g; rw [sum_eq_single_of_mem a ha (fun j hj ne ↦ ?_), eb a ha a ha]
    · simp
    · rw [eb j hj a ha]; simp [ne.symm]
  have st : P.toMatrix ∈ Matrix.rowStochastic ℝ S :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩
  have reach : ∀ y ∉ (A : Set S), ∃ n, ∃ a ∈ (A : Set S), 0 < (P.toMatrix ^ n) y a := by
    intro y _; obtain ⟨n, h⟩ := irr y z; exact ⟨n, z, hz, h⟩
  change deletionSaving P A x = g x
  exact Matrix.eq_of_harmonic st reach (fun y hy ↦ save_step irr size hy) harm
    (fun a ha ↦ (save_inside P ha).trans (bd a ha).symm) x

private lemma harmonic_bounds {P : StochasticMatrix M} (irr : reachable P) {A : Finset S}
    (non : A.Nonempty) (f : S → ℝ) {lo hi : ℝ} (bd : ∀ x ∈ A, lo ≤ f x ∧ f x ≤ hi)
    (harm : ∀ x ∉ A, f x = ∑ y, P.prob x y * f y) (x : S) : lo ≤ f x ∧ f x ≤ hi := by
  have st : P.toMatrix ∈ Matrix.rowStochastic ℝ S :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩
  have toA : ∀ x ∉ (A : Set S), ∃ n, ∃ a ∈ (A : Set S), 0 < (P.toMatrix ^ n) x a := by
    intro y _; obtain ⟨a, ha⟩ := non; obtain ⟨n, reach⟩ := irr y a; exact ⟨n, a, ha, reach⟩
  have avg_const (y : S) (r : ℝ) : ∑ z, P.prob y z * r = r := by rw [← sum_mul, P.row_sum, one_mul]
  constructor
  · apply sub_nonpos.mp; apply Matrix.nonpos_of_harmonic st toA (d := fun z ↦ lo - f z)
      _ (fun z hz ↦ sub_nonpos.mpr (bd z hz).1) x
    intro y hy; change lo - f y = ∑ z, P.prob y z * (lo - f z)
    simp_rw [mul_sub]; rw [sum_sub_distrib, avg_const, ← harm y hy]
  · apply sub_nonpos.mp; apply Matrix.nonpos_of_harmonic st toA (d := fun z ↦ f z - hi)
      _ (fun z hz ↦ sub_nonpos.mpr (bd z hz).2) x
    intro y hy; change f y - hi = ∑ z, P.prob y z * (f z - hi)
    simp_rw [mul_sub]; rw [sum_sub_distrib, avg_const, ← harm y hy]

/-- **Matthews' last-target estimate.** In an irreducible finite chain the sum of deletion
savings for a nonempty target set is between the lower and upper pairwise hitting bounds
on an ambient set containing the start and all targets (with the start outside the targets).
This is an estimate on one level, before summing the harmonic series.

Source: proved here in harmonic-function form from Levin and Peres,
[Thm. 11.2, Prop. 11.4, pp. 151–152](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=167),
following Matthews (1988). -/
public theorem deletion_bounds (P : StochasticMatrix M)
    (irr : ∀ x y, ∃ n : ℕ, 0 < (P.toMatrix ^ n) x y)
    (U : Finset S) {lo hi : ℝ} (pairs : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      lo ≤ (meanCover P {y} x).toReal ∧ (meanCover P {y} x).toReal ≤ hi) (A : Finset S)
    (sub : A ⊆ U) (non : A.Nonempty) (x : S) (hx : x ∈ U) (out : x ∉ A) :
    lo ≤ deletionSaving P A x ∧ deletionSaving P A x ≤ hi := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    rcases eq_or_lt_of_le (show 1 ≤ A.card from card_pos.mpr non) with one | many
    · obtain ⟨a, rfl⟩ := card_eq_one.mp one.symm
      have H := pairs x hx a (sub (mem_singleton_self _)) (by simpa using out)
      simpa [deletionSaving, empty_mean, C] using H
    · apply harmonic_bounds irr non _ _ (fun _ ho ↦ save_step irr many ho) x
      intro y hy; rw [save_inside P hy]
      apply ih (A.erase y) (erase_ssubset hy) ((erase_subset _ _).trans sub) _
        y (sub hy) (notMem_erase y A)
      apply card_pos.mp; rw [card_erase_of_mem hy]; omega

private lemma outside_bounds {P : StochasticMatrix M} (irr : reachable P) (U : Finset S) {lo hi : ℝ}
    (pairs : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → lo ≤ C P {y} x ∧ C P {y} x ≤ hi) (A : Finset S)
    (sub : A ⊆ U) (x : S) (hx : x ∈ U) (out : x ∉ A) :
    lo * (harmonic A.card : ℝ) ≤ C P A x ∧ C P A x ≤ hi * (harmonic A.card : ℝ) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | non
    · simp [empty_mean]
    have h := deletion_bounds P irr U pairs A sub non x hx out
    let n := A.card - 1
    have count : A.card = n + 1 := by have := card_pos.mpr non; dsimp [n]; omega
    have subbound a (ha : a ∈ A) := ih (A.erase a) (erase_ssubset ha) ((erase_subset _ _).trans sub)
      (fun h ↦ out (mem_of_mem_erase h))
    have low := sum_le_sum (s := A) (f := fun _ ↦ lo * (harmonic n : ℝ))
      (g := fun a ↦ C P (A.erase a) x)
      (fun a ha ↦ by simpa only [card_erase_of_mem ha] using (subbound a ha).1)
    have high := sum_le_sum (s := A) (g := fun _ ↦ hi * (harmonic n : ℝ))
      (f := fun a ↦ C P (A.erase a) x)
      (fun a ha ↦ by simpa only [card_erase_of_mem ha] using (subbound a ha).2)
    rw [sum_const, nsmul_eq_mul] at low high
    change lo ≤ (A.card : ℝ) * C P A x - ∑ i ∈ A, C P (A.erase i) x ∧
      (A.card : ℝ) * C P A x - ∑ i ∈ A, C P (A.erase i) x ≤ hi at h
    have pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr non)
    have hrec : (harmonic A.card : ℝ) = (harmonic n : ℝ) + (A.card : ℝ)⁻¹ := by
      rw [count, harmonic_succ]; push_cast; rfl
    rw [hrec]; constructor
    · apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ pos
      rw [mul_add, mul_add]; field_simp; linarith
    · apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ pos
      rw [mul_add, mul_add]; field_simp; linarith

/-- **Matthews bounds for a target set.** Start at any $x$ in a target set $U$. If mean
hitting times between distinct states in $U$ lie in $[l,h]$, the mean time to cover $U$
is finite and lies between $l H_{|U|-1}$ and $h H_{|U|-1}$. Excursions outside $U$ are
allowed. A singleton is already covered, even if the chain itself has other states.

Source: Levin and Peres,
[Thm. 11.2, Prop. 11.4, pp. 151–152](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=167);
P. Matthews, *Covering problems for Markov chains*, Ann. Probab. 16 (1988), 1215–1228. -/
public theorem subset_cover_bounds (P : StochasticMatrix M)
    (irr : ∀ x y, ∃ n : ℕ, 0 < (P.toMatrix ^ n) x y) (U : Finset S) (x : S) (hx : x ∈ U)
    {lo hi : ℝ} (pairs : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      lo ≤ (meanCover P {b} a).toReal ∧ (meanCover P {b} a).toReal ≤ hi) :
    meanCover P U x < ⊤ ∧ lo * (harmonic (U.card - 1) : ℝ) ≤ (meanCover P U x).toReal ∧
      (meanCover P U x).toReal ≤ hi * (harmonic (U.card - 1) : ℝ) := by
  have Q := outside_bounds irr U pairs (U.erase x) (erase_subset _ _) x hx (notMem_erase _ _)
  rw [card_erase_of_mem hx, erase_start] at Q; exact ⟨finite_mean irr _ _, Q⟩

private lemma mono_cover (P : StochasticMatrix M) {A B : Finset S} (sub : A ⊆ B) (x : S) :
    meanCover P A x ≤ meanCover P B x := by
  rw [series, series]; apply tsum_le_tsum; intro n; apply measure_mono; intro w h
  obtain ⟨a, ha, avoid⟩ := missing_iff.mp h; exact missing_iff.mpr ⟨a, sub ha, avoid⟩

/-- **Nonnegativity of the deletion saving for a finite cover mean.** Dropping any one target
can only shorten coverage. Finiteness of the original mean suffices; the chain need not be
irreducible. Without finiteness the real projection of infinity is zero.

Source: derived from the pathwise cover-time convention in Levin and Peres,
[§11.1, p. 150](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=166). -/
public theorem deletionSaving_nonneg_of_finite (P : StochasticMatrix M) (A : Finset S) (x : S)
    (fin : meanCover P A x ≠ ⊤) : 0 ≤ deletionSaving P A x := by
  unfold deletionSaving
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ _a ∈ A, (meanCover P A x).toReal := Finset.sum_le_sum fun a _ =>
      ENNReal.toReal_mono fin (mono_cover P (Finset.erase_subset a A) x)
    _ = _ := by simp

/-- **Global upper bound and subset lower bound on the same walk.** If all pairwise mean
hitting times are at most $h$, then from every start the expected cover time of all $M+1$
states is at most $hH_M$. A subset $U$ whose distinct pairs have mean hitting time at
least $l$ gives the lower bound $lH_{|U|-1}$ from every start in $U$. The pairwise means
here are canonical first-entry expectations, with zero additional time at the target.

Source: Levin and Peres,
[Thm. 11.2, Prop. 11.4, pp. 151–152](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=167),
following Matthews (1988). -/
public theorem matthews_bounds (P : StochasticMatrix M)
    (irr : ∀ x y, ∃ n : ℕ, 0 < (P.toMatrix ^ n) x y)
    (U : Finset S) (x : S) (hx : x ∈ U) {lo hi : ℝ}
    (upper : ∀ a b : S, a ≠ b → (meanCover P {b} a).toReal ≤ hi)
    (lower : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → lo ≤ (meanCover P {b} a).toReal) :
    lo * (harmonic (U.card - 1) : ℝ) ≤ (meanCover P univ x).toReal ∧
      (meanCover P univ x).toReal ≤ hi * (harmonic M : ℝ) := by
  have sub := subset_cover_bounds P irr U x hx
    (fun a ha b hb ne ↦ ⟨lower a ha b hb ne, upper a b ne⟩)
  have all := subset_cover_bounds P irr univ x (mem_univ _) (lo := 0)
    (fun a _ b _ ne ↦ ⟨ENNReal.toReal_nonneg, upper a b ne⟩)
  exact ⟨sub.2.1.trans (ENNReal.toReal_mono all.1.ne (mono_cover P (subset_univ U) x)),
    by simpa using all.2.2⟩

private lemma uniform_hit (M : ℕ) (x a : Fin (M + 1)) (ne : x ≠ a) :
    C (StochasticMatrix.uniform M) {a} x = ((M + 1 : ℕ) : ℝ) := by
  let P := StochasticMatrix.uniform M
  have irr : reachable P := fun i j ↦
    ⟨1, by rw [pow_one]; exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))⟩
  have ae := ae_hittingAfter_lt_top P {a} (fun y _ ↦ hit_pos irr y a)
  let u (y : Fin (M + 1)) : ℝ := if y = a then 0 else (M + 1 : ℕ)
  have solve (y) (h : y ∉ ({a}:Set (Fin (M + 1)))) : u y = 1+∑ z, P.prob y z * u z := by
    have nou : y ≠ a := h
    have term z : P.prob y z * u z = if z = a then (0 : ℝ) else 1 := by
      by_cases e : z = a <;> simp [u, e, P, StochasticMatrix.prob_uniform,
        inv_mul_cancel₀ (by positivity : (M : ℝ) + 1 ≠ 0)]
    rw [sum_congr rfl (fun z _ ↦ term z)]
    have setEq : (univ.filter fun z : Fin (M + 1) ↦ ¬ z = a) = univ.erase a := by ext; simp
    simp [u, nou, Finset.sum_ite, setEq, card_erase_of_mem, add_comm]
  have eq := (lintegral_hittingAfter_unique P {a} ae).2.2.2 u solve
    (fun b hb ↦ by simp [u, show b = a from hb])
  rw [C, meanCover_singleton]; change _ = _; exact (congrFun eq x).symm.trans (ite_eq_right ne)

/-- **Sharpness on the complete graph with self-loops.** Each step chooses one of the
$M+1$ states uniformly. For any target set containing the starting state, the mean time
to visit the whole set equals $(M+1)H_{|U|-1}$, attaining both Matthews bounds. This
includes the zero waiting time for a singleton target set.

Source: Levin and Peres,
[§11.2, Example 11.3, p. 151](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=167),
which notes sharpness for all states. The target-set form follows here from the same equal
pairwise hitting times. -/
public theorem uniform_cover (M : ℕ) (U : Finset (Fin (M + 1))) (x : Fin (M + 1)) (hx : x ∈ U) :
    (meanCover (StochasticMatrix.uniform M) U x).toReal =
      ((M + 1 : ℕ) : ℝ) * (harmonic (U.card - 1) : ℝ) := by
  let P := StochasticMatrix.uniform M
  have irr : reachable P := fun i j ↦
    ⟨1, by rw [pow_one]; exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))⟩
  have H := subset_cover_bounds P irr U x hx
    (fun a _ b _ ne ↦ ⟨(uniform_hit M a b ne).ge, (uniform_hit M a b ne).le⟩)
  exact H.2.2.antisymm H.2.1

end MathlibExt.Probability.FiniteMarkovChain.Matthews
