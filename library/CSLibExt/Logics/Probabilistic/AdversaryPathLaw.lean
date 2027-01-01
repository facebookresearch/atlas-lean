/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.RegularSafetyProperty
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The path law of a Markov decision process

A path law of a Markov decision process assigns to each adversary and state `s` a probability
measure on the infinite paths from `s` that gives the cylinder of every history starting at `s` the
probability of that history under the adversary (`RegularSafetyPropertyWanted.PathLaw`). This file
constructs one from the path measure of the Markov chain that the adversary induces on histories
(`adversaryPathLaw`), shows that it is the only one (`pathLaw_unique`), and proves the one-step
formula `lintegral_hist_step`: conditionally on the first `n` steps, the next action follows the
adversary and the next state the transition law of that action.

## References

* [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
  probabilistic systems* (§3, Definitions 7, 8 and 10)][forejt2011automated] (not read; unverified)
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.Probabilistic.AdversaryPathLaw

open MarkovDecisionProcessWanted RegularSafetyPropertyWanted

variable {S A AP : Type*} [Fintype S] [Fintype A] {M : MDP S A AP} {s : S}

/-! ### Histories along a path -/

private theorem legal_concat (u : S) (l : List (A × S)) (a : A) (t : S) :
    Legal M u (l ++ [(a, t)]) ↔ Legal M u l ∧ Enabled M (l.foldl (fun _ p ↦ p.2) u) a ∧
      0 < weight M (l.foldl (fun _ p ↦ p.2) u) a t := by
  induction l generalizing u with
  | nil => simp [Legal]
  | cons p l ih => simp only [List.cons_append, Legal, ih, List.foldl_cons, and_assoc]

private theorem trace_succ (x : InfinitePath M s) (n : ℕ) :
    x.trace (n + 1) = ((x.trace n).1, (x.trace n).2 ++ [(x.actions n, x.states (n + 1))]) := by
  simp only [InfinitePath.trace, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
    Fin.val_last]

private theorem trace_last (x : InfinitePath M s) (n : ℕ) :
    (x.trace n).2.foldl (fun _ p ↦ p.2) (x.trace n).1 = x.states n := by
  cases n with
  | zero => simp [InfinitePath.trace]
  | succ n => simp [trace_succ]

private theorem legal_trace (x : InfinitePath M s) (n : ℕ) :
    Legal M (x.trace n).1 (x.trace n).2 := by
  induction n with
  | zero => simp [InfinitePath.trace, Legal]
  | succ n ih =>
    rw [trace_succ, legal_concat, trace_last]
    exact ⟨ih, x.step_enabled n, x.step_pos n⟩

/-- **History of the first steps of a path.** For an infinite path $x$ of a Markov decision process
and $n \ge 0$, the history that lists the first state of $x$, its first $n$ actions and the states
they lead to. -/
def hist (x : InfinitePath M s) (n : ℕ) : History M := ⟨x.trace n, legal_trace x n⟩

/-- For every infinite path `x` and every `n`, the last state of the history of the first `n` steps
of `x` is the state of `x` at time `n`. -/
theorem hist_last (x : InfinitePath M s) (n : ℕ) : (hist x n).last = x.states n :=
  trace_last x n

private theorem hist_length (x : InfinitePath M s) (n : ℕ) : (hist x n).length = n := by
  simp [hist, History.length, InfinitePath.trace]

private theorem hist_origin (x : InfinitePath M s) (n : ℕ) : (hist x n).origin = s := x.starts

/-- For every infinite path `x` and all `m` and `k`, the first `m` steps of the history of the first
`m + k` steps of `x` form the history of the first `m` steps of `x`. -/
theorem hist_prefix (x : InfinitePath M s) (m k : ℕ) :
    (hist x (m + k)).prefix m = hist x m := by
  apply Subtype.ext
  induction k with
  | zero =>
    have h := hist_length x m
    simp only [History.length] at h
    simp only [History.prefix, History.origin, add_zero]
    rw [List.take_of_length_le h.le]
  | succ k ih =>
    rw [← ih]
    have h := hist_length x (m + k)
    simp only [History.length] at h
    simp only [History.prefix, History.origin, hist, ← add_assoc, trace_succ]
    rw [List.take_append_of_le_length]
    change m ≤ (hist x (m + k)).val.2.length
    omega

private theorem hist_eq_iff (x : InfinitePath M s) (ρ : History M) :
    hist x ρ.length = ρ ↔ x ∈ cylinder s ρ :=
  Subtype.ext_iff

/-- The one-step extension of a history. -/
private def snoc (ρ : History M) (a : A) (t : S) (ha : Enabled M ρ.last a)
    (ht : 0 < weight M ρ.last a t) : History M :=
  ⟨(ρ.origin, ρ.val.2 ++ [(a, t)]), (legal_concat _ _ _ _).2 ⟨ρ.property, ha, ht⟩⟩

private theorem snoc_length (ρ : History M) (a : A) (t : S) (ha : Enabled M ρ.last a)
    (ht : 0 < weight M ρ.last a t) : (snoc ρ a t ha ht).length = ρ.length + 1 := by
  simp [snoc, History.length]

private noncomputable def factor (σ : Adversary M) (ρ : History M) (i : ℕ) : ℝ≥0∞ :=
  if h : i < ρ.length then
    σ.actionLaw (ρ.prefix i) (ρ.val.2.get ⟨i, h⟩).1 *
      weight M (ρ.prefix i).last (ρ.val.2.get ⟨i, h⟩).1 (ρ.val.2.get ⟨i, h⟩).2
  else 1

private theorem probability_eq_range (σ : Adversary M) (ρ : History M) :
    ρ.probability σ = ∏ i ∈ Finset.range ρ.length, factor σ ρ i := by
  rw [History.probability_eq_prod, Finset.prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [factor, dite_eq_left i.isLt]
    rfl

private theorem probability_snoc (σ : Adversary M) (ρ : History M) (a : A) (t : S)
    (ha : Enabled M ρ.last a) (ht : 0 < weight M ρ.last a t) :
    (snoc ρ a t ha ht).probability σ =
      ρ.probability σ * (σ.actionLaw ρ a * weight M ρ.last a t) := by
  have hp : ∀ i ≤ ρ.length, (snoc ρ a t ha ht).prefix i = ρ.prefix i := fun i hi ↦
    Subtype.ext (Prod.ext rfl (List.take_append_of_le_length hi))
  have hself : ρ.prefix ρ.length = ρ := Subtype.ext (Prod.ext rfl (List.take_length))
  rw [probability_eq_range, probability_eq_range, snoc_length, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    have hg : (snoc ρ a t ha ht).val.2.get ⟨i, by
        have := snoc_length ρ a t ha ht
        simp only [History.length] at this hi' ⊢
        omega⟩ = ρ.val.2.get ⟨i, hi'⟩ := by
      simp only [snoc, List.get_eq_getElem]
      exact List.getElem_append_left hi'
    rw [factor, factor, dite_eq_left hi', dite_eq_left (by rw [snoc_length]; omega), hg,
      hp i hi'.le]
  · have hg : (snoc ρ a t ha ht).val.2.get ⟨ρ.length, by
        have := snoc_length ρ a t ha ht
        simp only [History.length] at this ⊢
        omega⟩ = (a, t) := by
      simp [snoc, History.length]
    rw [factor, dite_eq_left (by rw [snoc_length]; omega), hg, hp _ le_rfl, hself]

private theorem cylinder_eq_empty {ρ : History M} (h : ρ.origin ≠ s) :
    cylinder s ρ = (∅ : Set (InfinitePath M s)) :=
  eq_empty_of_forall_notMem fun x hx ↦ by
    rw [← hist_eq_iff] at hx
    exact h (hx ▸ hist_origin x _)

/-- If the action `a` is enabled at the state `u`, the weights of the transitions from `u` under `a`
sum to one over all states; this is `PMF.tsum_coe` for the transition law of `a` at `u`. -/
theorem sum_weight {u : S} {a : A} (h : Enabled M u a) : ∑ t, weight M u a t = 1 := by
  obtain ⟨p, hp⟩ := h
  simp_rw [weight_of_transition_eq_some hp]
  rw [← tsum_fintype (L := SummationFilter.unconditional S)]
  exact p.tsum_coe

/-- For all states `u` and `t` and every action `a`, enabled at `u` or not, the weight of the
transition from `u` to `t` under `a` is finite; for an enabled action this is `PMF.apply_ne_top`,
and for a disabled one the weight is zero. -/
theorem weight_ne_top (u : S) (a : A) (t : S) : weight M u a t ≠ ∞ := by
  rcases h : M.transition u a with _ | p
  · simp [weight, h]
  · rw [weight_of_transition_eq_some h]
    exact p.apply_ne_top t

/-! ### The one-step formula for path laws -/

private theorem measurableSet_hist (n : ℕ) (ρ : History M) :
    MeasurableSet {x : InfinitePath M s | hist x n = ρ} := by
  by_cases h : ρ.length = n
  · subst h
    simp_rw [hist_eq_iff]
    exact MeasurableSpace.measurableSet_generateFrom ⟨ρ, rfl⟩
  · have h0 : {x : InfinitePath M s | hist x n = ρ} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ h (by rw [← hx, hist_length])
    rw [h0]
    exact MeasurableSet.empty

/-- For every `n` and every function `φ` from histories to a measurable space, the map that sends an
infinite path from `s` to the value of `φ` at the history of its first `n` steps is measurable for
the σ-algebra generated by the cylinders. -/
theorem measurable_hist {β : Type*} [MeasurableSpace β] (n : ℕ) (φ : History M → β) :
    Measurable fun x : InfinitePath M s ↦ φ (hist x n) := by
  intro B _
  have : (fun x : InfinitePath M s ↦ φ (hist x n)) ⁻¹' B =
      ⋃ ρ : {ρ : History M // φ ρ ∈ B}, {x | hist x n = ρ.val} := by
    ext x
    simp
  rw [this]
  exact MeasurableSet.iUnion fun ρ ↦ measurableSet_hist n ρ.val

private def lastAction (ρ : History M) : Option (A × S) := ρ.val.2.getLast?

private theorem lastAction_hist (x : InfinitePath M s) (n : ℕ) :
    lastAction (hist x (n + 1)) = some (x.actions n, x.states (n + 1)) := by
  simp [lastAction, hist, trace_succ]

/-- For every `n` and every function `φ` from states to a measurable space, the map that sends an
infinite path from `s` to the value of `φ` at its state at time `n` is measurable for the σ-algebra
generated by the cylinders. -/
theorem measurable_states (n : ℕ) {β : Type*} [MeasurableSpace β] (φ : S → β) :
    Measurable fun x : InfinitePath M s ↦ φ (x.states n) := by
  simpa only [hist_last] using measurable_hist (s := s) (M := M) n fun ρ ↦ φ ρ.last

/-- For every `n` and every function `φ` of a history, an action and a state with values in a
measurable space, the map that sends an infinite path from `s` to the value of `φ` at the history of
its first `n` steps, its action at time `n` and its state at time `n + 1` is measurable for the
σ-algebra generated by the cylinders. -/
theorem measurable_step (n : ℕ) {β : Type*} [MeasurableSpace β]
    (φ : History M → A → S → β) :
    Measurable fun x : InfinitePath M s ↦ φ (hist x n) (x.actions n) (x.states (n + 1)) := by
  rcases isEmpty_or_nonempty (InfinitePath M s) with h | ⟨⟨x₀⟩⟩
  · exact measurable_of_empty _
  have := measurable_hist (s := s) (M := M) (n + 1) fun ρ ↦
    φ (ρ.prefix n) ((lastAction ρ).getD (x₀.actions 0, s)).1
      ((lastAction ρ).getD (x₀.actions 0, s)).2
  simpa only [hist_prefix, lastAction_hist, Option.getD_some] using this

variable (L : PathLaw M) (σ : Adversary M)

/-- The probability that the first `n` steps form the history `ρ`, the next action is `a` and the
next state is `t` is the probability that the first `n` steps form `ρ`, times the probability that
the adversary takes `a` after `ρ`, times the weight of the transition to `t`. -/
private theorem measure_hist_step (n : ℕ) (ρ : History M) (a : A) (t : S) :
    L.μ σ s {x | hist x n = ρ ∧ x.actions n = a ∧ x.states (n + 1) = t} =
      L.μ σ s {x | hist x n = ρ} * (σ.actionLaw ρ a * weight M ρ.last a t) := by
  by_cases hρ : ρ.length = n ∧ ρ.origin = s
  swap
  · have h0 : {x : InfinitePath M s | hist x n = ρ} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro rfl
      exact hρ ⟨hist_length x n, hist_origin x n⟩
    have h1 : {x : InfinitePath M s |
        hist x n = ρ ∧ x.actions n = a ∧ x.states (n + 1) = t} = ∅ :=
      subset_empty_iff.1 fun x hx ↦ h0 ▸ (show x ∈ {x | hist x n = ρ} from hx.1)
    rw [h0, h1, measure_empty, zero_mul]
  obtain ⟨rfl, ho⟩ := hρ
  by_cases hl : Enabled M ρ.last a ∧ 0 < weight M ρ.last a t
  · have h1 : {x : InfinitePath M s | hist x ρ.length = ρ ∧ x.actions ρ.length = a ∧
        x.states (ρ.length + 1) = t} = cylinder s (snoc ρ a t hl.1 hl.2) := by
      ext x
      have hsnoc : hist x (ρ.length + 1) = snoc ρ a t hl.1 hl.2 ↔
          (x.trace ρ.length).1 = ρ.val.1 ∧
            (x.trace ρ.length).2 ++ [(x.actions ρ.length, x.states (ρ.length + 1))] =
              ρ.val.2 ++ [(a, t)] := by
        refine Subtype.ext_iff.trans ?_
        change x.trace (ρ.length + 1) = (ρ.val.1, ρ.val.2 ++ [(a, t)]) ↔ _
        rw [trace_succ, Prod.mk.injEq]
      have hhist : hist x ρ.length = ρ ↔
          (x.trace ρ.length).1 = ρ.val.1 ∧ (x.trace ρ.length).2 = ρ.val.2 :=
        Subtype.ext_iff.trans Prod.ext_iff
      rw [← hist_eq_iff, snoc_length, hsnoc, mem_ofPred_eq, hhist, List.append_singleton_inj,
        Prod.mk.injEq, and_assoc]
    have h2 : {x : InfinitePath M s | hist x ρ.length = ρ} = cylinder s ρ :=
      Set.ext fun x ↦ hist_eq_iff x ρ
    rw [h1, h2, L.measure_cylinder σ s ρ ho, L.measure_cylinder σ s (snoc ρ a t hl.1 hl.2) ho,
      probability_snoc]
  · have hz : σ.actionLaw ρ a * weight M ρ.last a t = 0 := by
      by_contra hne
      have := mul_ne_zero_iff.1 hne
      exact hl ⟨σ.admissible ρ a (pos_iff_ne_zero.2 this.1), pos_iff_ne_zero.2 this.2⟩
    rw [hz, mul_zero]
    refine measure_mono_null (t := ∅) (fun x hx ↦ hl ?_) measure_empty
    obtain ⟨h1, h2, h3⟩ := hx
    have := hist_last x ρ.length
    rw [h1] at this
    rw [this, ← h2, ← h3]
    exact ⟨x.step_enabled _, x.step_pos _⟩

/-- **One-step formula for path laws.** Let $\mu$ be a path law of a Markov decision process with
finite sets of states and actions, $\sigma$ an adversary, $s$ a state, $n \ge 0$, and $\varphi$ a
function with values in $[0, \infty]$ of a history, an action and a state. For an infinite path
$\pi = s_0 a_0 s_1 a_1 \cdots$ write $\pi_n$ for the history of its first $n$ steps. Then
$$\int \varphi(\pi_n, a_n, s_{n+1})\, d\mu_{\sigma,s}(\pi) =
  \int \sum_a \sigma(\pi_n)(a) \sum_t \delta(s_n, a)(t)\, \varphi(\pi_n, a, t)\,
  d\mu_{\sigma,s}(\pi),$$
where $\delta(s_n, a)(t) = 0$ if $a$ is not enabled at $s_n$. So, conditionally on the first $n$
steps, the next action follows the adversary and the next state the transition law of that action.

The proof is given here, from the probabilities of the cylinders. -/
theorem lintegral_hist_step (n : ℕ) (φ : History M → A → S → ℝ≥0∞) :
    ∫⁻ x, φ (hist x n) (x.actions n) (x.states (n + 1)) ∂L.μ σ s =
      ∫⁻ x, ∑ a, σ.actionLaw (hist x n) a *
        ∑ t, weight M (x.states n) a t * φ (hist x n) a t ∂L.μ σ s := by
  let _ : MeasurableSpace (History M) := ⊤
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSpace S := ⊤
  have hX : Measurable fun x : InfinitePath M s ↦ (hist x n, x.actions n, x.states (n + 1)) :=
    measurable_step n fun ρ a t ↦ (ρ, a, t)
  have hH : Measurable fun x : InfinitePath M s ↦ hist x n := measurable_hist n id
  have h1 := lintegral_map (μ := L.μ σ s) (f := fun p : History M × A × S ↦ φ p.1 p.2.1 p.2.2)
    .of_discrete hX
  have h2 := lintegral_map (μ := L.μ σ s) (f := fun ρ : History M ↦ ∑ a, σ.actionLaw ρ a *
    ∑ t, weight M ρ.last a t * φ ρ a t) measurable_from_top hH
  simp only [hist_last] at h2
  rw [← h1, ← h2, lintegral_countable', lintegral_countable', tsum_prod']
  refine tsum_congr fun ρ ↦ ?_
  rw [Measure.map_apply hH (measurableSet_singleton _), tsum_fintype, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Measure.map_apply hX (measurableSet_singleton _)]
  have := measure_hist_step (s := s) L σ n ρ a t
  have he : (fun x : InfinitePath M s ↦ (hist x n, x.actions n, x.states (n + 1))) ⁻¹'
      {(ρ, a, t)} = {x | hist x n = ρ ∧ x.actions n = a ∧ x.states (n + 1) = t} := by
    ext x
    simp
  rw [he, this]
  change _ = _ * _ * L.μ σ s {x | hist x n = ρ}
  ring

/-! ### Construction of the path law -/

private theorem snoc_injective {ρ : History M} {a a' : A} {t t' : S} {ha : Enabled M ρ.last a}
    {ht : 0 < weight M ρ.last a t} {ha' : Enabled M ρ.last a'} {ht' : 0 < weight M ρ.last a' t'}
    (h : snoc ρ a t ha ht = snoc ρ a' t' ha' ht') : a = a' ∧ t = t' := by
  have := congrArg (fun η : History M ↦ η.val.2) h
  simpa [snoc] using this

private theorem snoc_last (ρ : History M) (a : A) (t : S) (ha : Enabled M ρ.last a)
    (ht : 0 < weight M ρ.last a t) : (snoc ρ a t ha ht).last = t := by
  simp [snoc, History.last]

open scoped Classical in
/-- The one-step extension of a history, or the history itself if the step is not possible. -/
private noncomputable def extend (ρ : History M) (a : A) (t : S) : History M :=
  if h : Enabled M ρ.last a ∧ 0 < weight M ρ.last a t then snoc ρ a t h.1 h.2 else ρ

open scoped Classical in
/-- The transition law of an enabled action, and a point mass for a disabled one. -/
private noncomputable def stepLaw (M : MDP S A AP) (u : S) (a : A) : PMF S :=
  if h : Enabled M u a then h.choose else PMF.pure u

private theorem stepLaw_apply {u : S} {a : A} (h : Enabled M u a) (t : S) :
    stepLaw M u a t = weight M u a t := by
  rw [stepLaw, dite_eq_left h, weight_of_transition_eq_some h.choose_spec]

/-- The Markov chain on histories induced by an adversary. -/
private noncomputable def chain (σ : Adversary M) : DTMC (History M) AP where
  initial := root M M.initial
  transition ρ := (σ.actionLaw ρ).bind fun a ↦ (stepLaw M ρ.last a).map (extend ρ a)
  label ρ := M.label ρ.last

private theorem chain_transition_snoc (σ : Adversary M) (ρ : History M) (a : A) (t : S)
    (ha : Enabled M ρ.last a) (ht : 0 < weight M ρ.last a t) :
    (chain σ).transition ρ (snoc ρ a t ha ht) = σ.actionLaw ρ a * weight M ρ.last a t := by
  classical
  have hext (a' : A) (t' : S) : snoc ρ a t ha ht = extend ρ a' t' ↔ a' = a ∧ t' = t := by
    unfold extend
    split_ifs with h
    · exact ⟨fun h' ↦ (snoc_injective h').imp Eq.symm Eq.symm, by rintro ⟨rfl, rfl⟩; rfl⟩
    · refine ⟨fun h' ↦ ?_, by rintro ⟨rfl, rfl⟩; exact absurd ⟨ha, ht⟩ h⟩
      have := congrArg History.length h'
      rw [snoc_length] at this
      omega
  simp only [chain, PMF.bind_apply, PMF.map_apply, hext]
  rw [tsum_eq_single a fun a' h ↦ by simp [h], tsum_eq_single t fun t' h ↦ by simp [h]]
  simp [stepLaw_apply ha]

private theorem exists_of_chain_transition_pos {σ : Adversary M} {ρ η : History M}
    (h : 0 < (chain σ).transition ρ η) : ∃ a t ha ht, η = snoc ρ a t ha ht := by
  classical
  have h' : η ∈ ((chain σ).transition ρ).support := (PMF.mem_support_iff _ _).2 h.ne'
  simp only [chain, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h'
  obtain ⟨a, ha, t, ht, rfl⟩ := h'
  have hen := σ.admissible ρ a (pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 ha))
  rw [PMF.mem_support_iff, stepLaw_apply hen] at ht
  exact ⟨a, t, hen, pos_iff_ne_zero.2 ht, dite_eq_left ⟨hen, pos_iff_ne_zero.2 ht⟩⟩

private theorem chain_step {σ : Adversary M} (x : (chain σ).InfinitePath (root M s)) (n : ℕ) :
    ∃ p : A × S, ∃ (ha : Enabled M (x.states n).last p.1)
      (ht : 0 < weight M (x.states n).last p.1 p.2), x.states (n + 1) =
        snoc (x.states n) p.1 p.2 ha ht := by
  obtain ⟨a, t, ha, ht, h⟩ := exists_of_chain_transition_pos (x.step_pos n)
  exact ⟨(a, t), ha, ht, h⟩

/-- The path of the decision process read off a path of the induced chain. -/
private noncomputable def decode {σ : Adversary M} (x : (chain σ).InfinitePath (root M s)) :
    InfinitePath M s where
  states n := (x.states n).last
  actions n := (chain_step x n).choose.1
  starts := by rw [x.starts]; rfl
  step_enabled n := (chain_step x n).choose_spec.choose
  step_pos n := by
    obtain ⟨ht, h⟩ := (chain_step x n).choose_spec.choose_spec
    have : (x.states (n + 1)).last = (chain_step x n).choose.2 := by
      conv_lhs => rw [h]
      exact snoc_last _ _ _ _ _
    rw [this]
    exact ht

private theorem hist_decode {σ : Adversary M} (x : (chain σ).InfinitePath (root M s)) (n : ℕ) :
    hist (decode x) n = x.states n := by
  induction n with
  | zero =>
    rw [x.starts]
    exact Subtype.ext (Prod.ext (decode x).starts rfl)
  | succ n ih =>
    obtain ⟨ht, h⟩ := (chain_step x n).choose_spec.choose_spec
    have hlast : (decode x).states (n + 1) = (chain_step x n).choose.2 := by
      change (x.states (n + 1)).last = _
      conv_lhs => rw [h]
      exact snoc_last _ _ _ _ _
    rw [h]
    refine Subtype.ext ?_
    change (decode x).trace (n + 1) = _
    rw [trace_succ, hlast]
    change ((hist (decode x) n).val.1, (hist (decode x) n).val.2 ++ _) = _
    rw [ih]
    rfl

private theorem prefix_succ (ρ : History M) (i : Fin ρ.length) :
    ∃ ha ht, ρ.prefix (i + 1) =
      snoc (ρ.prefix i) (ρ.val.2.get i).1 (ρ.val.2.get i).2 ha ht := by
  have h : (ρ.prefix (i + 1)).val.2 = (ρ.prefix i).val.2 ++ [ρ.val.2.get i] := by
    simp only [History.prefix]
    exact List.take_succ_eq_append_getElem i.isLt
  have hl := (ρ.prefix (i + 1)).property
  rw [h] at hl
  have hl' := (legal_concat (ρ.prefix i).origin (ρ.prefix i).val.2 (ρ.val.2.get i).1
    (ρ.val.2.get i).2).1 hl
  exact ⟨hl'.2.1, hl'.2.2, Subtype.ext (Prod.ext rfl h)⟩

/-- If the probability of the history `ρ` under `σ` is not zero, the prefixes of `ρ` form a finite
path of the chain induced by `σ`, from the history of length zero at the first state of `ρ`. The
hypothesis gives every step the positive probability that a finite path of the chain requires. -/
private noncomputable def prefixPath (σ : Adversary M) (ρ : History M)
    (h : ρ.probability σ ≠ 0) :
    (chain σ).FinitePath (root M ρ.origin) ρ.length where
  states i := ρ.prefix i
  starts := rfl
  step_pos i := by
    obtain ⟨ha, ht, he⟩ := prefix_succ ρ i
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [he, chain_transition_snoc]
    rw [History.probability_eq_prod] at h
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))

private theorem prefixPath_probability (σ : Adversary M) (ρ : History M)
    (h : ρ.probability σ ≠ 0) : (prefixPath σ ρ h).probability = ρ.probability σ := by
  rw [History.probability_eq_prod]
  refine DTMC.FinitePath.probability_eq_of_transitions _ _ fun i ↦ ?_
  obtain ⟨ha, ht, he⟩ := prefix_succ ρ i
  simp only [prefixPath, Fin.val_succ, Fin.val_castSucc]
  rw [he, chain_transition_snoc]

private theorem decode_preimage (σ : Adversary M) (ρ : History M) (h : ρ.probability σ ≠ 0) :
    (decode ⁻¹' cylinder ρ.origin ρ : Set ((chain σ).InfinitePath (root M ρ.origin))) =
      DTMC.cylinder (prefixPath σ ρ h) := by
  ext x
  rw [mem_preimage, ← hist_eq_iff, hist_decode, DTMC.mem_cylinder_iff]
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ i.isLt)
    change x.states i = ρ.prefix i
    rw [← hist_decode, ← hist_prefix _ _ k, hist_decode, ← hk, hx]
  · have := hx (Fin.last _)
    rw [Fin.val_last] at this
    rw [this]
    exact Subtype.ext (Prod.ext rfl List.take_length)

private theorem decode_preimage_of_probability_eq_zero (σ : Adversary M) (ρ : History M)
    (h : ρ.probability σ = 0) :
    (decode ⁻¹' cylinder s ρ : Set ((chain σ).InfinitePath (root M s))) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_preimage, ← hist_eq_iff, hist_decode] at hx
  have hpre (i : ℕ) (hi : i ≤ ρ.length) : x.states i = ρ.prefix i := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    rw [← hist_decode, ← hist_prefix _ _ k, hist_decode, ← hk, hx]
  rw [History.probability_eq_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  obtain ⟨ha, ht, he⟩ := prefix_succ ρ i
  have := x.step_pos i
  rw [hpre i i.isLt.le, hpre (i + 1) i.isLt, he, chain_transition_snoc, hi] at this
  exact this.ne rfl

private theorem measurable_decode (σ : Adversary M) (s : S) :
    Measurable (decode : (chain σ).InfinitePath (root M s) → InfinitePath M s) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨ρ, rfl⟩
  by_cases h : ρ.probability σ = 0
  · rw [decode_preimage_of_probability_eq_zero σ ρ h]
    exact .empty
  by_cases hs : ρ.origin = s
  · subst hs
    rw [decode_preimage σ ρ h]
    exact DTMC.measurableSet_cylinder _
  · rw [cylinder_eq_empty hs, preimage_empty]
    exact .empty

/-- **The path law of a Markov decision process.** Let $M$ be a Markov decision process with finite
sets of states and actions. An adversary $\sigma$ of $M$ induces a Markov chain on the countable set
of histories: from a history $\rho$ with last state $u$, the chain moves to $\rho$ followed by an
action $a$ enabled at $u$ and a state $t$ with probability $\sigma(\rho)(a)\,\delta(u, a)(t)$. A
path of this chain from the history of length zero at a state $s$ determines an infinite path of $M$
from $s$, and $\mu_{\sigma,s}$ is the image of the chain's path measure under this map. It is a
probability measure that gives the cylinder of each history starting at $s$ the probability of that
history under $\sigma$, so $\mu$ is a path law of $M$; by `pathLaw_unique` it is the only one.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
probabilistic systems* (§3, the induced chain of Definition 10 and its path measure)]
[forejt2011automated] (not read; unverified). -/
noncomputable def adversaryPathLaw (M : MDP S A AP) : PathLaw M where
  μ σ s := ((chain σ).pathMeasure (root M s)).map decode
  isProbabilityMeasure σ s := by
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_decode σ s).aemeasurable).2 inferInstance
  measure_cylinder σ s ρ hs := by
    subst hs
    rw [Measure.map_apply (measurable_decode σ _)
      (MeasurableSpace.measurableSet_generateFrom ⟨ρ, rfl⟩)]
    by_cases h : ρ.probability σ = 0
    · rw [decode_preimage_of_probability_eq_zero σ ρ h, measure_empty, h]
    · rw [decode_preimage σ ρ h, DTMC.pathMeasure_cylinder, prefixPath_probability]

/-- **Uniqueness of the path law.** A Markov decision process with finitely many states and actions
has only one path law: for every adversary $\sigma$ and state $s$, two probability measures on the
infinite paths from $s$ that give the cylinder of each history starting at $s$ its probability
under $\sigma$ are equal, since the cylinders generate the σ-algebra and are closed under nonempty
intersections.

The proof is given here, by the uniqueness theorem for finite measures on a π-system. -/
theorem pathLaw_unique (L L' : PathLaw M) : L = L' := by
  have h : L.μ = L'.μ := by
    funext σ s
    have := L.isProbabilityMeasure σ s
    have := L'.isProbabilityMeasure σ s
    refine ext_of_generate_finite _ rfl ?_ ?_ (by simp)
    · have nested {ρ η : History M} (hle : ρ.length ≤ η.length)
          (h : (cylinder s ρ ∩ cylinder s η).Nonempty) : cylinder s η ⊆ cylinder s ρ := by
        obtain ⟨x, hx, hy⟩ := h
        intro y hyη
        rw [← hist_eq_iff] at hx hy hyη ⊢
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        rw [← hist_prefix y _ k, ← hk, hyη, ← hy, hk, hist_prefix, hx]
      rintro _ ⟨ρ, rfl⟩ _ ⟨η, rfl⟩ h
      rcases le_total ρ.length η.length with hle | hle
      · exact ⟨η, (inter_eq_right.2 (nested hle h)).symm⟩
      · exact ⟨ρ, (inter_eq_left.2 (nested hle (inter_comm _ _ ▸ h))).symm⟩
    · rintro _ ⟨ρ, rfl⟩
      by_cases hs : ρ.origin = s
      · rw [L.measure_cylinder σ s ρ hs, L'.measure_cylinder σ s ρ hs]
      · rw [cylinder_eq_empty hs, measure_empty, measure_empty]
  cases L
  cases L'
  cases h
  rfl

end Cslib.Probabilistic.AdversaryPathLaw
