/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordSources
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Termination of stopping sources

A stopping source emits letters until it draws its stop outcome. From every live state some
finite path of positive probability reaches a state with a positive chance of stopping. This
file proves that the source then stops with probability one: the first-hit masses of the
complete words sum to one.

## Main results

* `StoppingSource.isProbabilityMeasure_wordLaw`: the word law of a stopping source is a
  probability measure.
* `stopping_probability`: the same statement in its wanted form.

## Implementation notes

The proof follows the mass that is still live after `n` letters. One more letter maps a
live-mass vector `f` to `transfer f`, where `transfer f s` sums `row s (some (a, t)) * f t` over
letters `a` and states `t`. The mass of the complete words of length `n` is the `n`-th iterate
of `transfer` applied to the stop masses, and it plus the mass still live after `n + 1`
letters is the mass live after `n` letters. Choosing for every state a length at which it
stops with positive probability gives a number `J` of letters after which at most a fraction
`c < 1` of any live mass is still live, so the live mass decays like `c ^ k` after `k * J`
letters.

`stopping_probability` keeps the namespace `Cslib.Automata.WordProbability` in which it was
stated, so its full name matches its page. Its section repeats the variables of the wanted
statement's section, measurable singletons included; like its wanted form, the theorem does not
assume those singletons.

## References

* [J. Michaliszyn and J. Otop, *Non-deterministic weighted automata evaluated over Markov
  chains* (Section 2.1, p. 6)][michaliszyn2020nondeterministic]: terminating Markov chains.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory Filter Topology
open scoped ENNReal

variable {α S : Type*} [Fintype α] [Fintype S]

namespace StoppingSource

variable (M : StoppingSource α S)

/-- One more letter: the live mass `transfer f s` from `s` when `f t` is live from `t`. -/
private noncomputable def transfer (f : S → ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  ∑ a, ∑ t, M.row s (some (a, t)) * f t

private theorem transfer_add (f g : S → ℝ≥0∞) :
    M.transfer (f + g) = M.transfer f + M.transfer g := by
  funext s
  simp [transfer, mul_add, Finset.sum_add_distrib]

private theorem transfer_mono {f g : S → ℝ≥0∞} (h : f ≤ g) : M.transfer f ≤ M.transfer g :=
  fun s => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t _ => by gcongr; exact h t

private theorem transfer_const_mul (c : ℝ≥0∞) (f : S → ℝ≥0∞) :
    M.transfer (fun s => c * f s) = fun s => c * M.transfer f s := by
  funext s
  simp only [transfer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

private theorem iterate_transfer_add (n : ℕ) (f g : S → ℝ≥0∞) :
    M.transfer^[n] (f + g) = M.transfer^[n] f + M.transfer^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, transfer_add]

private theorem iterate_transfer_mono (n : ℕ) {f g : S → ℝ≥0∞} (h : f ≤ g) :
    M.transfer^[n] f ≤ M.transfer^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply'] using M.transfer_mono ih

private theorem iterate_transfer_const_mul (n : ℕ) (c : ℝ≥0∞) (f : S → ℝ≥0∞) :
    M.transfer^[n] (fun s => c * f s) = fun s => c * M.transfer^[n] f s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, transfer_const_mul]

/-- From every state, the stop and the letters have total probability one. -/
private theorem row_none_add_transfer_one (s : S) :
    M.row s none + M.transfer (fun _ => 1) s = 1 := by
  have h := (M.row s).tsum_coe
  rw [tsum_fintype, Fintype.sum_option, Fintype.sum_prod_type] at h
  simpa [transfer] using h

/-- The words of length `n` from `s`, stop included, have total mass
`transfer^[n] (row · none) s`. -/
private theorem sum_pathMass_ofFn (n : ℕ) (s : S) :
    ∑ v : Fin n → α, pathMass (fun i a j => M.row i (some (a, j))) (fun i => M.row i none)
      (List.ofFn v) s = M.transfer^[n] (fun i => M.row i none) s := by
  induction n generalizing s with
  | zero => simp [pathMass]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type,
      Function.iterate_succ_apply']
    simp only [Fin.consEquiv_apply, List.ofFn_cons, pathMass]
    simp only [transfer]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ih]

/-- The words of length `n` stop with the mass `transfer^[n] (row · none)`, and the mass still
live after `n + 1` letters is the rest of the mass live after `n` letters. -/
private theorem stop_add_live (n : ℕ) :
    M.transfer^[n] (fun i => M.row i none) + M.transfer^[n + 1] (fun _ => 1) =
      M.transfer^[n] (fun _ => 1) := by
  rw [Function.iterate_succ_apply, ← iterate_transfer_add]
  congr 1
  funext s
  exact M.row_none_add_transfer_one s

private theorem sum_stop_add_live (N : ℕ) (s : S) :
    ∑ n ∈ Finset.range N, M.transfer^[n] (fun i => M.row i none) s +
      M.transfer^[N] (fun _ => 1) s = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, ← Pi.add_apply (M.transfer^[N] _), stop_add_live, ih]

/-- From every state the source stops after some number of letters with positive probability. -/
private theorem exists_stop_pos (s : S) : ∃ m, 0 < M.transfer^[m] (fun i => M.row i none) s := by
  obtain ⟨t, hst, ht⟩ := M.reachesStop s
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, ht⟩
  | @head x y h _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨a, ha⟩ := h
    refine ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    set g := M.transfer^[m] (fun i => M.row i none)
    calc 0 < M.row x (some (a, y)) * g y := ENNReal.mul_pos ha.ne' hm.ne'
      _ ≤ ∑ t, M.row x (some (a, t)) * g t :=
          Finset.single_le_sum (f := fun t => M.row x (some (a, t)) * g t)
            (fun _ _ => zero_le) (Finset.mem_univ y)
      _ ≤ M.transfer g x :=
          Finset.single_le_sum (f := fun a => ∑ t, M.row x (some (a, t)) * g t)
            (fun _ _ => zero_le) (Finset.mem_univ a)

/-- The mass still live after `n` letters tends to zero. -/
private theorem iInf_live_eq_zero (s : S) : ⨅ n, M.transfer^[n] (fun _ => 1) s = 0 := by
  classical
  choose m hm using M.exists_stop_pos
  set J := Finset.univ.sup m + 1
  set live : ℕ → S → ℝ≥0∞ := fun n => M.transfer^[n] (fun _ => 1)
  have hlive_lt : ∀ i, live J i < 1 := by
    intro i
    have h := M.sum_stop_add_live J i
    have hmJ : m i < J := Nat.lt_add_one_of_le (Finset.le_sup (f := m) (Finset.mem_univ i))
    have hpos : 0 < ∑ n ∈ Finset.range J, M.transfer^[n] (fun i => M.row i none) i :=
      lt_of_lt_of_le (hm i) (Finset.single_le_sum
        (f := fun n => M.transfer^[n] (fun i => M.row i none) i) (fun _ _ => zero_le)
        (Finset.mem_range.mpr hmJ))
    have hne : live J i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq h)
    calc live J i < live J i + ∑ n ∈ Finset.range J, M.transfer^[n] (fun i => M.row i none) i :=
          ENNReal.lt_add_right hne hpos.ne'
      _ = 1 := by rw [add_comm]; exact h
  set c := Finset.univ.sup (live J)
  have hc : c < 1 := (Finset.sup_lt_iff (by simp)).mpr fun i _ => hlive_lt i
  have hJ : live J ≤ fun i => c * (fun _ => (1 : ℝ≥0∞)) i := fun i => by
    simpa using Finset.le_sup (f := live J) (Finset.mem_univ i)
  have hdecay : ∀ k i, live (k * J) i ≤ c ^ k := by
    intro k
    induction k with
    | zero => intro i; simp [live]
    | succ k ih =>
      intro i
      calc live ((k + 1) * J) i = M.transfer^[k * J] (live J) i := by
            simp only [live, add_mul, one_mul, Function.iterate_add_apply]
        _ ≤ M.transfer^[k * J] (fun i => c * (fun _ => (1 : ℝ≥0∞)) i) i :=
            M.iterate_transfer_mono _ hJ i
        _ = c * live (k * J) i := by rw [iterate_transfer_const_mul]
        _ ≤ c * c ^ k := by gcongr; exact ih i
        _ = c ^ (k + 1) := (pow_succ' c k).symm
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
    fun k => (iInf_le _ (k * J)).trans (hdecay k s)) zero_le

/-- From an initially live state `s`, the complete words have total mass one. -/
private theorem tsum_pathMass (s : S) :
    ∑' w, pathMass (fun i a j => M.row i (some (a, j))) (fun i => M.row i none) w s = 1 := by
  rw [← (List.equivSigmaTuple (α := α)).symm.tsum_eq, tsum_sigma']
  simp only [List.equivSigmaTuple_symm_apply, tsum_fintype, sum_pathMass_ofFn]
  rw [ENNReal.tsum_eq_iSup_nat]
  have h : ∀ N, ∑ n ∈ Finset.range N, M.transfer^[n] (fun i => M.row i none) s =
      1 - M.transfer^[N] (fun _ => 1) s := fun N =>
    ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq (M.sum_stop_add_live N s)))
      (M.sum_stop_add_live N s)
  simp only [h, ← ENNReal.sub_iInf, iInf_live_eq_zero, tsub_zero]

/-- **Stopping sources terminate.** Let a stopping source with a finite alphabet and a finite set
$S$ of states emit, from each state $s$, a letter $a$ together with a next state $t$ with
probability $p(s, a, t)$, or stop with probability $p(s, \mathrm{stop})$, these probabilities
summing to $1$. Suppose that from every state some finite sequence of emissions of positive
probability leads to a state with a positive probability of stopping. Then the masses of the
complete words, a word $a_1 \cdots a_n$ from the initial state $s_0$ having the mass
$$\sum_{s_1, \dots, s_n} p(s_0, a_1, s_1) \cdots p(s_{n-1}, a_n, s_n)\, p(s_n, \mathrm{stop}),$$
sum to $1$; a source whose initial state is already terminal emits the empty word with
certainty. So the sum of Dirac measures weighted by the word masses is a probability measure,
for any σ-algebra on the words; when one-word sets are measurable, it gives each of them the
mass of its word.

Source: [J. Michaliszyn and J. Otop, *Non-deterministic weighted automata evaluated over Markov
chains* (Section 2.1, p. 6)][michaliszyn2020nondeterministic], which states it for terminating
Markov chains, from every state of which a terminating state is reached with positive
probability; the proof is derived here. -/
instance isProbabilityMeasure_wordLaw [MeasurableSpace (List α)] :
    IsProbabilityMeasure M.wordLaw := by
  classical
  constructor
  simp only [wordLaw, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rcases h : M.initial with _ | s
  · simp [wordMass, h]
  · simpa [wordMass, h] using M.tsum_pathMass s

end StoppingSource

section FiniteWords
variable [MeasurableSpace (List α)] [MeasurableSingletonClass (List α)]

-- The wanted statement does not assume measurable singletons, so this section's assumption is
-- omitted; the instance `StoppingSource.isProbabilityMeasure_wordLaw` proves the statement.
omit [MeasurableSingletonClass (List α)] in
/-- Positive reachability of a stop from every live state of a finite chain implies
almost sure termination: the first-hit masses sum to one. -/
theorem stopping_probability (M : StoppingSource α S) : IsProbabilityMeasure M.wordLaw :=
  M.isProbabilityMeasure_wordLaw

end FiniteWords

end Cslib.Automata.WordProbability
