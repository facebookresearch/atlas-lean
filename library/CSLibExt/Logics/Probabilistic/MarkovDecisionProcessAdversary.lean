/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import CSLibExt.Logics.Probabilistic.MarkovDecisionProcess

/-!
# Markov decision processes and adversaries

An adversary of a finite Markov decision process induces a discrete-time Markov chain on the
histories of the process: from a history `ρ`, the chain moves to the one-step extension of `ρ` by
an action `a` and a state `t` with the adversary's probability of `a` at `ρ` times the
probability of moving to `t` under `a`. Its paths decode into infinite paths of the process, and
the image of its path measure from a state `s` gives the cylinder of each history starting at `s`
the probability of that history. For a memoryless adversary, the path law from `(none, s)` of a
finite chain on pairs of a previous action and a current state is the law of the encoded paths
from `s`. `adversary_induced_chain_exists` states this, together with the descriptions of
deterministic and memoryless adversaries.

## Implementation notes

The decoding reads off, at each step of a path of the induced chain, the unique action and state
that the step appends. The finite chain reads the adversary's law at the one-state history of the
current state, and its path law is identified through `DTMC.pathMeasure_unique`.

## References

* [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
  probabilistic systems* (§3, Definitions 10 and 11 and the paragraph on probability spaces after
  them, pp. 7–8)][forejt2011automated]
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cslib.Probabilistic.MarkovDecisionProcessWanted

/-! ### Paths of a discrete-time Markov chain -/

private theorem measurableSet_states {X L : Type*} [Countable X] (D : DTMC X L) (x₀ : X)
    (n : ℕ) (B : Set X) : MeasurableSet {x : D.InfinitePath x₀ | x.states n ∈ B} := by
  have hinj : Function.Injective (DTMC.FinitePath.states (D := D) (s := x₀) (n := n)) := by
    rintro ⟨a, ha, hpa⟩ ⟨b, hb, hpb⟩ h
    cases h
    rfl
  have : Countable (D.FinitePath x₀ n) := hinj.countable
  have he : {x : D.InfinitePath x₀ | x.states n ∈ B} =
      ⋃ p : D.FinitePath x₀ n, ⋃ _ : p.states (Fin.last n) ∈ B, DTMC.cylinder p := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro hx
      exact ⟨⟨fun i ↦ x.states i, x.starts, fun i ↦ x.step_pos i⟩, hx,
        DTMC.mem_cylinder_iff.2 fun _ ↦ rfl⟩
    · rintro ⟨p, hp, hx⟩
      have h := DTMC.mem_cylinder_iff.1 hx (Fin.last n)
      rw [Fin.val_last] at h
      rwa [h]
  rw [he]
  exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ DTMC.measurableSet_cylinder p

private theorem measurable_states {X L : Type*} [Countable X] [MeasurableSpace X]
    (D : DTMC X L) (x₀ : X) : Measurable (fun x : D.InfinitePath x₀ ↦ x.states) := by
  rw [measurable_pi_iff]
  exact fun n ↦ measurable_to_countable' fun c ↦ measurableSet_states D x₀ n {c}

/-- The paths that follow a given finite sequence of states have the product of its transition
probabilities as their measure; this is zero if the sequence is not a finite path. -/
private theorem pathMeasure_states {X L : Type*} [Countable X] (D : DTMC X L) (x₀ : X) (n : ℕ)
    (v : Fin (n + 1) → X) (h0 : v 0 = x₀) :
    D.pathMeasure x₀ {x | ∀ i : Fin (n + 1), x.states i = v i} =
      ∏ i : Fin n, D.transition (v i.castSucc) (v i.succ) := by
  by_cases hpos : ∀ i : Fin n, 0 < D.transition (v i.castSucc) (v i.succ)
  · let p : D.FinitePath x₀ n := ⟨v, h0, hpos⟩
    have hp : {x : D.InfinitePath x₀ | ∀ i : Fin (n + 1), x.states i = v i} = DTMC.cylinder p :=
      Set.ext fun x ↦ (DTMC.mem_cylinder_iff (p := p) (x := x)).symm
    rw [hp, DTMC.pathMeasure_cylinder]
    exact DTMC.FinitePath.probability_eq_of_transitions p _ fun i ↦ rfl
  · obtain ⟨i, hi⟩ := not_forall.1 hpos
    have hi0 : D.transition (v i.castSucc) (v i.succ) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hi)
    have hempty : {x : D.InfinitePath x₀ | ∀ i : Fin (n + 1), x.states i = v i} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h := x.step_pos i
      rw [show x.states i = v i.castSucc from hx i.castSucc,
        show x.states (i + 1) = v i.succ from hx i.succ, hi0] at h
      exact lt_irrefl _ h
    rw [hempty, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i) hi0]

section InducedChain

variable {S A AP : Type*} [Fintype S] [Fintype A] {M : MDP S A AP}

/-! ### Histories -/

private theorem IsExtension.val_eq {ρ η : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) : η.val = (ρ.origin, ρ.val.2 ++ [(a, t)]) :=
  h

private theorem IsExtension.origin_eq {ρ η : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) : η.origin = ρ.origin := by
  change η.val.1 = ρ.origin
  rw [h.val_eq]

private theorem IsExtension.list_eq {ρ η : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) : η.val.2 = ρ.val.2 ++ [(a, t)] :=
  congrArg Prod.snd h.val_eq

private theorem IsExtension.last_eq {ρ η : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) : η.last = t := by
  change η.val.2.foldl (fun _ p ↦ p.2) η.origin = t
  rw [h.list_eq, List.foldl_concat]

private theorem IsExtension.length_eq {ρ η : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) : η.length = ρ.length + 1 := by
  change η.val.2.length = ρ.val.2.length + 1
  rw [h.list_eq, List.length_append, List.length_singleton]

private theorem IsExtension.unique {ρ η η' : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) (h' : IsExtension ρ η' a t) : η = η' :=
  Subtype.ext (h.val_eq.trans h'.val_eq.symm)

private theorem IsExtension.inj {ρ η : History M} {a b : A} {t u : S}
    (h : IsExtension ρ η a t) (h' : IsExtension ρ η b u) : a = b ∧ t = u := by
  have := List.append_cancel_left (h.list_eq.symm.trans h'.list_eq)
  simpa using this

private theorem IsExtension.prefix_eq {ρ η : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) {i : ℕ} (hi : i ≤ ρ.length) : η.prefix i = ρ.prefix i := by
  apply Subtype.ext
  change (η.origin, η.val.2.take i) = (ρ.origin, ρ.val.2.take i)
  rw [h.origin_eq, h.list_eq, List.take_append_of_le_length hi]

private theorem legal_append_iff (M : MDP S A AP) (s : S) (l : List (A × S)) (a : A) (t : S) :
    Legal M s (l ++ [(a, t)]) ↔ Legal M s l ∧ Enabled M (l.foldl (fun _ p ↦ p.2) s) a ∧
      0 < weight M (l.foldl (fun _ p ↦ p.2) s) a t := by
  induction l generalizing s with
  | nil => simp [Legal]
  | cons p l ih =>
    obtain ⟨b, u⟩ := p
    simp only [List.cons_append, Legal, List.foldl_cons, ih, and_assoc]

private theorem exists_isExtension (ρ : History M) {a : A} {t : S} (ha : Enabled M ρ.last a)
    (ht : 0 < weight M ρ.last a t) : ∃ η : History M, IsExtension ρ η a t :=
  ⟨⟨(ρ.origin, ρ.val.2 ++ [(a, t)]), (legal_append_iff M _ _ a t).2 ⟨ρ.property, ha, ht⟩⟩, rfl⟩

private theorem prefix_zero (ρ : History M) : ρ.prefix 0 = root M ρ.origin :=
  Subtype.ext (by simp [History.prefix, root])

private theorem prefix_of_length_eq (ρ : History M) {n : ℕ} (h : ρ.length = n) :
    ρ.prefix n = ρ := by
  subst h
  exact Subtype.ext (by simp [History.prefix, History.length, History.origin])

private theorem isExtension_prefix_succ (ρ : History M) {i : ℕ} (hi : i < ρ.val.2.length) :
    IsExtension (ρ.prefix i) (ρ.prefix (i + 1)) ρ.val.2[i].1 ρ.val.2[i].2 := by
  change (ρ.origin, ρ.val.2.take (i + 1)) = (ρ.origin, ρ.val.2.take i ++ [(_, _)])
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

/-- The previous action, if any, and the current state of a history. -/
private def lastStep (ρ : History M) : Option A × S :=
  (ρ.val.2.getLast?.map Prod.fst, ρ.last)

private theorem IsExtension.lastStep_eq {ρ η : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) : lastStep η = (some a, t) := by
  unfold lastStep
  rw [h.last_eq, h.list_eq, List.getLast?_concat]
  rfl

/-! ### Weights and adversaries -/

private theorem sum_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a, p a = 1 := by
  rw [← p.tsum_coe]
  exact (tsum_fintype _).symm

private theorem sum_weight {s : S} {a : A} (h : Enabled M s a) : ∑ t, weight M s a t = 1 := by
  obtain ⟨p, hp⟩ := h
  simp only [weight, hp]
  exact sum_pmf p

private theorem actionLaw_eq_zero (σ : Adversary M) {ρ : History M} {a : A}
    (h : ¬ Enabled M ρ.last a) : σ.actionLaw ρ a = 0 := by
  by_contra h'
  exact h (σ.admissible ρ a (pos_iff_ne_zero.2 h'))

private theorem sum_actionLaw_mul_weight (σ : Adversary M) (ρ : History M) :
    ∑ a, ∑ t, σ.actionLaw ρ a * weight M ρ.last a t = 1 := by
  have h : ∀ a, ∑ t, σ.actionLaw ρ a * weight M ρ.last a t = σ.actionLaw ρ a := by
    intro a
    rw [← Finset.mul_sum]
    by_cases ha : Enabled M ρ.last a
    · rw [sum_weight ha, mul_one]
    · rw [actionLaw_eq_zero σ ha, zero_mul]
  rw [Finset.sum_congr rfl fun a _ ↦ h a]
  exact sum_pmf _

/-! ### The chain on histories -/

open Classical in
/-- The one-step mass from `ρ` to `η`: the adversary's probability of the appended action times
the transition probability of the appended state, or zero if `η` does not extend `ρ`. -/
private noncomputable def stepMass (σ : Adversary M) (ρ η : History M) : ℝ≥0∞ :=
  ∑ p : A × S, if IsExtension ρ η p.1 p.2 then σ.actionLaw ρ p.1 * weight M ρ.last p.1 p.2 else 0

private theorem stepMass_of_isExtension (σ : Adversary M) {ρ η : History M} {a : A} {t : S}
    (h : IsExtension ρ η a t) : stepMass σ ρ η = σ.actionLaw ρ a * weight M ρ.last a t := by
  unfold stepMass
  rw [Finset.sum_eq_single (a, t), ite_eq_left h]
  · intro p _ hp
    rw [ite_eq_right]
    intro h'
    obtain ⟨h1, h2⟩ := h.inj h'
    exact hp (Prod.ext h1.symm h2.symm)
  · intro hp
    exact absurd (Finset.mem_univ _) hp

private theorem stepMass_of_not (σ : Adversary M) {ρ η : History M}
    (h : ¬ ∃ a t, IsExtension ρ η a t) : stepMass σ ρ η = 0 :=
  Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h' ↦ h ⟨p.1, p.2, h'⟩

open Classical in
private theorem tsum_ite_isExtension (σ : Adversary M) (ρ : History M) (p : A × S) :
    (∑' η : History M, if IsExtension ρ η p.1 p.2 then
      σ.actionLaw ρ p.1 * weight M ρ.last p.1 p.2 else 0) =
      σ.actionLaw ρ p.1 * weight M ρ.last p.1 p.2 := by
  by_cases h : ∃ η₀, IsExtension ρ η₀ p.1 p.2
  · obtain ⟨η₀, h₀⟩ := h
    rw [tsum_eq_single η₀ fun η hη ↦ ite_eq_right fun h' ↦ hη (h'.unique h₀), ite_eq_left h₀]
  · have h0 : σ.actionLaw ρ p.1 * weight M ρ.last p.1 p.2 = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := ENNReal.mul_pos_iff.1 (pos_iff_ne_zero.2 hne)
      exact h (exists_isExtension ρ (σ.admissible ρ p.1 h1) h2)
    simp [h0]

private theorem hasSum_stepMass (σ : Adversary M) (ρ : History M) :
    HasSum (stepMass σ ρ) 1 := by
  rw [CompleteLattice.summable.hasSum_iff]
  unfold stepMass
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  simp only [tsum_ite_isExtension]
  rw [Fintype.sum_prod_type]
  exact sum_actionLaw_mul_weight σ ρ

/-- The chain on finite histories induced by an adversary. -/
private noncomputable def inducedChain (M : MDP S A AP) (σ : Adversary M) :
    DTMC (History M) AP where
  initial := root M M.initial
  transition ρ := ⟨stepMass σ ρ, hasSum_stepMass σ ρ⟩
  label ρ := M.label ρ.last

private theorem inducedChain_transition (σ : Adversary M) (ρ η : History M) :
    (inducedChain M σ).transition ρ η = stepMass σ ρ η :=
  rfl

private theorem exists_stepPair {σ : Adversary M} {ρ₀ : History M}
    (x : (inducedChain M σ).InfinitePath ρ₀) (n : ℕ) :
    ∃ p : A × S, IsExtension (x.states n) (x.states (n + 1)) p.1 p.2 := by
  by_contra h
  have h' : ¬ ∃ a t, IsExtension (x.states n) (x.states (n + 1)) a t :=
    fun ⟨a, t, ht⟩ ↦ h ⟨(a, t), ht⟩
  have hpos := x.step_pos n
  rw [inducedChain_transition, stepMass_of_not σ h'] at hpos
  exact lt_irrefl _ hpos

/-- The action and state appended at step `n` of a path of the induced chain. -/
private noncomputable def stepPair {σ : Adversary M} {ρ₀ : History M}
    (x : (inducedChain M σ).InfinitePath ρ₀) (n : ℕ) : A × S :=
  (exists_stepPair x n).choose

private theorem isExtension_stepPair {σ : Adversary M} {ρ₀ : History M}
    (x : (inducedChain M σ).InfinitePath ρ₀) (n : ℕ) :
    IsExtension (x.states n) (x.states (n + 1)) (stepPair x n).1 (stepPair x n).2 :=
  (exists_stepPair x n).choose_spec

private theorem transition_stepPair {σ : Adversary M} {ρ₀ : History M}
    (x : (inducedChain M σ).InfinitePath ρ₀) (n : ℕ) :
    (inducedChain M σ).transition (x.states n) (x.states (n + 1)) =
      σ.actionLaw (x.states n) (stepPair x n).1 *
        weight M (x.states n).last (stepPair x n).1 (stepPair x n).2 :=
  stepMass_of_isExtension σ (isExtension_stepPair x n)

private theorem pos_stepPair {σ : Adversary M} {ρ₀ : History M}
    (x : (inducedChain M σ).InfinitePath ρ₀) (n : ℕ) :
    0 < σ.actionLaw (x.states n) (stepPair x n).1 ∧
      0 < weight M (x.states n).last (stepPair x n).1 (stepPair x n).2 := by
  have h := x.step_pos n
  rw [transition_stepPair] at h
  exact ENNReal.mul_pos_iff.1 h

private theorem last_states_succ {σ : Adversary M} {ρ₀ : History M}
    (x : (inducedChain M σ).InfinitePath ρ₀) (n : ℕ) :
    (x.states (n + 1)).last = (stepPair x n).2 :=
  (isExtension_stepPair x n).last_eq

/-- An infinite path of the induced chain, read as an infinite path of the MDP. -/
private noncomputable def decodePath (σ : Adversary M) (s : S)
    (x : (inducedChain M σ).InfinitePath (root M s)) : InfinitePath M s where
  states n := (x.states n).last
  actions n := (stepPair x n).1
  starts := by rw [x.starts]; rfl
  step_enabled n := σ.admissible _ _ (pos_stepPair x n).1
  step_pos n := by
    rw [last_states_succ]
    exact (pos_stepPair x n).2

private theorem states_val (σ : Adversary M) (s : S)
    (x : (inducedChain M σ).InfinitePath (root M s)) (n : ℕ) :
    (x.states n).val = (decodePath σ s x).trace n := by
  induction n with
  | zero =>
    change (x.states 0).val = ((x.states 0).last, List.ofFn _)
    rw [x.starts, List.ofFn_zero]
    rfl
  | succ n ih =>
    have h1 : (x.states n).origin = ((decodePath σ s x).trace n).1 := congrArg Prod.fst ih
    have h2 : (x.states n).val.2 = ((decodePath σ s x).trace n).2 := congrArg Prod.snd ih
    rw [(isExtension_stepPair x n).val_eq, h1, h2]
    simp only [InfinitePath.trace, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
      Fin.val_last]
    rw [show (decodePath σ s x).states (n + 1) = (stepPair x n).2 from last_states_succ x n]
    rfl

private theorem length_states {σ : Adversary M} {s : S}
    (x : (inducedChain M σ).InfinitePath (root M s)) (n : ℕ) : (x.states n).length = n := by
  induction n with
  | zero => rw [x.starts]; rfl
  | succ n ih => rw [(isExtension_stepPair x n).length_eq, ih]

private theorem prefix_states {σ : Adversary M} {s : S}
    (x : (inducedChain M σ).InfinitePath (root M s)) {i n : ℕ} (h : i ≤ n) :
    (x.states n).prefix i = x.states i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.1 h
    exact prefix_of_length_eq _ (length_states x 0)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [(isExtension_stepPair x n).prefix_eq (by rw [length_states]; omega), ih (by omega)]
    · exact prefix_of_length_eq _ (length_states x _)

private theorem states_eq_iff {σ : Adversary M} {s : S}
    (x : (inducedChain M σ).InfinitePath (root M s)) (ρ : History M) :
    x.states ρ.length = ρ ↔ ∀ i : Fin (ρ.length + 1), x.states i = ρ.prefix i := by
  constructor
  · intro h i
    calc x.states i = (x.states ρ.length).prefix i :=
          (prefix_states x (Nat.lt_succ_iff.1 i.2)).symm
      _ = ρ.prefix i := by rw [h]
  · intro h
    have h' := h (Fin.last _)
    rwa [Fin.val_last, prefix_of_length_eq ρ rfl] at h'

private theorem measurableSet_cylinder (s : S) (ρ : History M) :
    MeasurableSet (cylinder s ρ) :=
  MeasurableSpace.measurableSet_generateFrom ⟨ρ, rfl⟩

private theorem preimage_decodePath_cylinder (σ : Adversary M) (s : S) (ρ : History M) :
    decodePath σ s ⁻¹' cylinder s ρ = {x | x.states ρ.length ∈ ({ρ} : Set (History M))} := by
  ext x
  simp only [mem_preimage, cylinder, mem_ofPred_eq, mem_singleton_iff]
  rw [← states_val]
  exact Subtype.ext_iff.symm

private theorem measurable_decodePath (σ : Adversary M) (s : S) :
    Measurable (decodePath σ s) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨ρ, rfl⟩
  rw [preimage_decodePath_cylinder]
  exact measurableSet_states _ _ _ _

private theorem map_decodePath_cylinder (σ : Adversary M) (s : S) (ρ : History M)
    (hρ : ρ.origin = s) :
    Measure.map (decodePath σ s) ((inducedChain M σ).pathMeasure (root M s)) (cylinder s ρ) =
      ρ.probability σ := by
  rw [Measure.map_apply (measurable_decodePath σ s) (measurableSet_cylinder s ρ)]
  have hset : decodePath σ s ⁻¹' cylinder s ρ =
      {x | ∀ i : Fin (ρ.length + 1), x.states i = ρ.prefix i} := by
    rw [preimage_decodePath_cylinder]
    ext x
    exact states_eq_iff x ρ
  rw [hset]
  refine (pathMeasure_states _ _ _ (fun i ↦ ρ.prefix i) ?_).trans ?_
  · rw [Fin.val_zero, prefix_zero, hρ]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.val_castSucc, Fin.val_succ, inducedChain_transition,
      stepMass_of_isExtension σ (isExtension_prefix_succ ρ i.2)]
    rfl

/-! ### The quotient chain of a memoryless adversary -/

/-- The one-step mass of the finite chain on previous actions and current states: the law of the
adversary at the root history of the current state, times the transition probability. -/
private noncomputable def quotMass (σ : Adversary M) (q q' : Option A × S) : ℝ≥0∞ :=
  q'.1.elim 0 fun a ↦ σ.actionLaw (root M q.2) a * weight M q.2 a q'.2

private theorem hasSum_quotMass (σ : Adversary M) (q : Option A × S) :
    HasSum (quotMass σ q) 1 := by
  rw [CompleteLattice.summable.hasSum_iff, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [quotMass, Option.elim, Finset.sum_const_zero, zero_add]
  exact sum_actionLaw_mul_weight σ (root M q.2)

/-- The finite chain on previous actions and current states. -/
private noncomputable def quotientChain (M : MDP S A AP) (σ : Adversary M) :
    DTMC (Option A × S) AP where
  initial := (none, M.initial)
  transition q := ⟨quotMass σ q, hasSum_quotMass σ q⟩
  label q := M.label q.2

private theorem encode_decodePath (σ : Adversary M) (s : S)
    (x : (inducedChain M σ).InfinitePath (root M s)) (n : ℕ) :
    (decodePath σ s x).encode n = lastStep (x.states n) := by
  cases n with
  | zero =>
    change (none, (x.states 0).last) = lastStep (x.states 0)
    rw [x.starts]
    rfl
  | succ n =>
    change (some (stepPair x n).1, (x.states (n + 1)).last) = lastStep (x.states (n + 1))
    rw [(isExtension_stepPair x n).lastStep_eq, last_states_succ]

private theorem encode_snd {s : S} (x : InfinitePath M s) (n : ℕ) :
    (x.encode n).2 = x.states n := by
  cases n <;> rfl

/-- For a memoryless adversary, the encoding of a decoded path of the induced chain is a path of
the quotient chain. -/
private noncomputable def liftPath (σ : Adversary M) (hσ : σ.Memoryless) (s : S)
    (x : (inducedChain M σ).InfinitePath (root M s)) :
    (quotientChain M σ).InfinitePath (none, s) where
  states n := (decodePath σ s x).encode n
  starts := by
    change (none, (decodePath σ s x).states 0) = (none, s)
    rw [(decodePath σ s x).starts]
  step_pos n := by
    change 0 < σ.actionLaw (root M ((decodePath σ s x).encode n).2) (stepPair x n).1 *
      weight M ((decodePath σ s x).encode n).2 (stepPair x n).1 (x.states (n + 1)).last
    rw [encode_snd, last_states_succ, hσ (root M ((decodePath σ s x).states n)) (x.states n) rfl]
    exact ENNReal.mul_pos_iff.2 (pos_stepPair x n)

private theorem trace_succ {s : S} (x : InfinitePath M s) (n : ℕ) :
    x.trace (n + 1) = ((x.trace n).1, (x.trace n).2 ++ [(x.actions n, x.states (n + 1))]) := by
  simp only [InfinitePath.trace, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc,
    Fin.val_last]

private theorem last_trace {s : S} (x : InfinitePath M s) (n : ℕ) :
    (x.trace n).2.foldl (fun _ p ↦ p.2) (x.trace n).1 = x.states n := by
  induction n with
  | zero =>
    change List.foldl _ (x.states 0) (List.ofFn _) = x.states 0
    rw [List.ofFn_zero]
    rfl
  | succ n ih =>
    rw [trace_succ]
    exact List.foldl_concat _ _ _ _

private theorem legal_trace {s : S} (x : InfinitePath M s) (n : ℕ) :
    Legal M (x.trace n).1 (x.trace n).2 := by
  induction n with
  | zero =>
    change Legal M _ (List.ofFn _)
    rw [List.ofFn_zero]
    trivial
  | succ n ih =>
    rw [trace_succ]
    refine (legal_append_iff M _ _ _ _).2 ⟨ih, ?_, ?_⟩
    · rw [last_trace]
      exact x.step_enabled n
    · rw [last_trace]
      exact x.step_pos n

/-- The history of the first `n` steps of an infinite MDP path. -/
private def traceHistory {s : S} (x : InfinitePath M s) (n : ℕ) : History M :=
  ⟨x.trace n, legal_trace x n⟩

private theorem lastStep_traceHistory {s : S} (x : InfinitePath M s) (n : ℕ) :
    lastStep (traceHistory x n) = x.encode n := by
  cases n with
  | zero =>
    change ((List.ofFn _).getLast?.map Prod.fst, (traceHistory x 0).last) = (none, x.states 0)
    rw [show (traceHistory x 0).last = x.states 0 from last_trace x 0, List.ofFn_zero]
    rfl
  | succ n =>
    have h : IsExtension (traceHistory x n) (traceHistory x (n + 1)) (x.actions n)
        (x.states (n + 1)) :=
      trace_succ x n
    exact h.lastStep_eq

private theorem measurableSet_encode_eq (s : S) (n : ℕ) (c : Option A × S) :
    MeasurableSet {x : InfinitePath M s | x.encode n = c} := by
  have he : {x : InfinitePath M s | x.encode n = c} =
      ⋃ (ρ : History M) (_ : ρ.length = n ∧ lastStep ρ = c), cylinder s ρ := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro rfl
      have hlen : (traceHistory x n).length = n := List.length_ofFn
      refine ⟨traceHistory x n, ⟨hlen, lastStep_traceHistory x n⟩, ?_⟩
      change x.trace (traceHistory x n).length = x.trace n
      rw [hlen]
    · rintro ⟨ρ, ⟨hlen, hc⟩, hx⟩
      have hx' : x.trace n = ρ.val := by
        rw [← hlen]
        exact hx
      have hρ : traceHistory x n = ρ := Subtype.ext hx'
      rw [← hc, ← hρ, lastStep_traceHistory]
  rw [he]
  exact MeasurableSet.iUnion fun ρ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_cylinder s ρ

private theorem measurable_encode [MeasurableSpace S] [MeasurableSpace (Option A)] (s : S) :
    Measurable (fun x : InfinitePath M s ↦ x.encode) := by
  rw [measurable_pi_iff]
  exact fun n ↦ measurable_to_countable' fun c ↦ measurableSet_encode_eq s n c

private theorem measurable_liftPath (σ : Adversary M) (hσ : σ.Memoryless) (s : S) :
    Measurable (liftPath σ hσ s) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨⟨n, q⟩, rfl⟩
  have he : liftPath σ hσ s ⁻¹' DTMC.cylinder q =
      ⋂ i : Fin (n + 1), decodePath σ s ⁻¹' {y | y.encode i = q.states i} := by
    ext x
    simp only [mem_preimage, mem_iInter, mem_ofPred_eq, DTMC.mem_cylinder_iff]
    rfl
  rw [he]
  exact MeasurableSet.iInter fun i ↦
    measurable_decodePath σ s (measurableSet_encode_eq s i (q.states i))

/-- A finite path of the quotient chain from `(none, s)` is the sequence of previous actions and
current states of the prefixes of a history from `s`. -/
private theorem exists_history (σ : Adversary M) (s : S) (n : ℕ)
    (v : Fin (n + 1) → Option A × S) (h0 : v 0 = (none, s))
    (hv : ∀ i : Fin n, 0 < (quotientChain M σ).transition (v i.castSucc) (v i.succ)) :
    ∃ ρ : History M, ρ.origin = s ∧ ρ.length = n ∧
      ∀ i : Fin (n + 1), lastStep (ρ.prefix i) = v i := by
  induction n with
  | zero =>
    refine ⟨root M s, rfl, rfl, fun i ↦ ?_⟩
    rw [Fin.fin_one_eq_zero i, h0]
    rfl
  | succ n ih =>
    obtain ⟨ρ, hρs, hρn, hρv⟩ := ih (fun i ↦ v i.castSucc) h0 fun i ↦ by
      simpa only [Fin.succ_castSucc] using hv i.castSucc
    have hlast := hv (Fin.last n)
    have hprev : v (Fin.last n).castSucc = lastStep ρ := by
      rw [← hρv (Fin.last n), Fin.val_last, prefix_of_length_eq ρ hρn]
    rcases hw : v (Fin.last n).succ with ⟨_ | a, t⟩
    · rw [hw] at hlast
      exact absurd hlast (lt_irrefl 0)
    · rw [hw, hprev] at hlast
      change 0 < σ.actionLaw (root M ρ.last) a * weight M ρ.last a t at hlast
      obtain ⟨h1, h2⟩ := ENNReal.mul_pos_iff.1 hlast
      obtain ⟨η, hη⟩ := exists_isExtension ρ (σ.admissible (root M ρ.last) a h1) h2
      refine ⟨η, hη.origin_eq.trans hρs, by rw [hη.length_eq, hρn], fun i ↦ ?_⟩
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.val_last, prefix_of_length_eq η (by rw [hη.length_eq, hρn]), hη.lastStep_eq,
          ← Fin.succ_last, hw]
      | cast j =>
        rw [Fin.val_castSucc, hη.prefix_eq (by rw [hρn]; exact Nat.lt_succ_iff.1 j.2)]
        exact hρv j

private theorem states_eq_of_lastStep {σ : Adversary M} {s : S}
    (x : (inducedChain M σ).InfinitePath (root M s)) (ρ : History M) (hρs : ρ.origin = s)
    {n : ℕ} (hρn : ρ.length = n)
    (h : ∀ i : Fin (n + 1), lastStep (x.states i) = lastStep (ρ.prefix i)) :
    ∀ i : Fin (n + 1), x.states i = ρ.prefix i := by
  suffices H : ∀ j, j ≤ n → x.states j = ρ.prefix j from fun i ↦ H i (Nat.lt_succ_iff.1 i.2)
  intro j
  induction j with
  | zero =>
    intro _
    rw [x.starts, prefix_zero, hρs]
  | succ j ih =>
    intro hj
    have hj' : j < ρ.val.2.length := by
      change j < ρ.length
      omega
    have e1 := isExtension_stepPair x j
    have e2 := isExtension_prefix_succ ρ hj'
    have hl : lastStep (x.states (j + 1)) = lastStep (ρ.prefix (j + 1)) := h ⟨j + 1, by omega⟩
    rw [e1.lastStep_eq, e2.lastStep_eq] at hl
    simp only [Prod.mk.injEq, Option.some.injEq] at hl
    rw [ih (by omega), hl.1, hl.2] at e1
    exact e1.unique e2

private theorem map_liftPath (σ : Adversary M) (hσ : σ.Memoryless) (s : S) :
    Measure.map (liftPath σ hσ s) ((inducedChain M σ).pathMeasure (root M s)) =
      (quotientChain M σ).pathMeasure (none, s) := by
  refine DTMC.pathMeasure_unique _ fun n q ↦ ?_
  rw [Measure.map_apply (measurable_liftPath σ hσ s) (DTMC.measurableSet_cylinder q)]
  obtain ⟨ρ, hρs, hρn, hρv⟩ := exists_history σ s n q.states q.starts q.step_pos
  have hset : liftPath σ hσ s ⁻¹' DTMC.cylinder q =
      {x | ∀ i : Fin (n + 1), x.states i = ρ.prefix i} := by
    ext x
    simp only [mem_preimage, DTMC.mem_cylinder_iff, mem_ofPred_eq]
    constructor
    · intro hx
      exact states_eq_of_lastStep x ρ hρs hρn fun i ↦
        (encode_decodePath σ s x i).symm.trans ((hx i).trans (hρv i).symm)
    · intro hx i
      exact (encode_decodePath σ s x i).trans ((congrArg lastStep (hx i)).trans (hρv i))
  rw [hset]
  refine (pathMeasure_states _ _ _ (fun i ↦ ρ.prefix i) ?_).trans ?_
  · rw [Fin.val_zero, prefix_zero, hρs]
  rw [DTMC.FinitePath.probability_eq_of_transitions q _ fun i ↦ rfl]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) < ρ.val.2.length := by
    change (i : ℕ) < ρ.length
    rw [hρn]
    exact i.2
  have e := isExtension_prefix_succ ρ hi
  rw [← hρv i.castSucc, ← hρv i.succ, Fin.val_castSucc, Fin.val_succ, e.lastStep_eq,
    inducedChain_transition, stepMass_of_isExtension σ e]
  change _ = σ.actionLaw (root M (ρ.prefix i).last) _ * weight M (ρ.prefix i).last _ _
  rw [hσ (root M (ρ.prefix i).last) (ρ.prefix i) rfl]

private theorem map_encode [MeasurableSpace S] [MeasurableSpace (Option A)] (σ : Adversary M)
    (hσ : σ.Memoryless) (s : S) :
    Measure.map (fun x : InfinitePath M s ↦ x.encode)
        (Measure.map (decodePath σ s) ((inducedChain M σ).pathMeasure (root M s))) =
      Measure.map (fun x : (quotientChain M σ).InfinitePath (none, s) ↦ x.states)
        ((quotientChain M σ).pathMeasure (none, s)) := by
  rw [Measure.map_map (measurable_encode s) (measurable_decodePath σ s), ← map_liftPath σ hσ s,
    Measure.map_map (measurable_states _ _) (measurable_liftPath σ hσ s)]
  rfl

end InducedChain

/--
A labelled finite MDP and an admissible randomized adversary induce a labelled DTMC on the
countable type of action-sensitive finite histories. Exactly the one-step extensions can
receive mass, with weight equal to the adversary's action probability times the transition
probability. For every chosen start, decoding the induced chain gives a probability measure
on the cylinder σ-algebra of infinite MDP paths, with the corresponding product formula.
Deterministic adversaries are enabled-action selectors; memoryless adversaries are state-based
action laws and have a finite labelled quotient on `Option A × S`, retaining both the previous
action and the current state. Its path law agrees with the encoded action-and-state path law
from every chosen start, with `none` marking time zero. The finite state and optional-action
types have discrete σ-algebras; encoded sequences have the product σ-algebra.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems*, SFM 2011, LNCS 6659, §3, Definitions 4, 7, 8 and 10, and the
quotient-chain discussion following Definition 11.
https://www.prismmodelchecker.org/papers/sfm11.pdf
-/
@[nolint unusedArguments] -- The statement fixes discrete σ-algebras; the proof does not use them.
public theorem adversary_induced_chain_exists
    (S A AP : Type*) [Fintype S] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace (Option A)] [DiscreteMeasurableSpace (Option A)]
    (M : MDP S A AP) (σ : Adversary M) :
    (σ.Deterministic ↔
      ∃ d : History M → A,
        (∀ ρ, Enabled M ρ.last (d ρ)) ∧
        ∀ ρ, σ.actionLaw ρ = PMF.pure (d ρ)) ∧
    (σ.Memoryless ↔
      ∃ policy : S → PMF A,
        (∀ s a, 0 < policy s a → Enabled M s a) ∧
        ∀ ρ, σ.actionLaw ρ = policy ρ.last) ∧
    ∃ D : DTMC (History M) AP,
      D.initial = root M M.initial ∧
      (∀ ρ, D.label ρ = M.label ρ.last) ∧
      (∀ (ρ η : History M) (a : A) (t : S), IsExtension ρ η a t →
        D.transition ρ η = σ.actionLaw ρ a * weight M ρ.last a t) ∧
      (∀ ρ η, (¬ ∃ a t, IsExtension ρ η a t) → D.transition ρ η = 0) ∧
      ∃ (decode : ∀ s, D.InfinitePath (root M s) → InfinitePath M s)
        (μ : ∀ s, Measure (InfinitePath M s)),
        (∀ s,
          Measurable (decode s) ∧
          (∀ x n, (x.states n).val = (decode s x).trace n) ∧
          μ s = Measure.map (decode s) (D.pathMeasure (root M s)) ∧
          IsProbabilityMeasure (μ s) ∧
          ∀ ρ : History M, ρ.origin = s → μ s (cylinder s ρ) = ρ.probability σ) ∧
        (σ.Memoryless →
          ∃ F : DTMC (Option A × S) AP,
            F.initial = (none, M.initial) ∧
            (∀ q, F.label q = M.label q.2) ∧
            (∀ (o : Option A) (s : S) (a : A) (t : S),
              F.transition (o, s) (some a, t) =
                σ.actionLaw (root M s) a * weight M s a t) ∧
            (∀ (o : Option A) (s t : S), F.transition (o, s) (none, t) = 0) ∧
            ∀ s,
              Measurable (fun x : InfinitePath M s => x.encode) ∧
              Measurable (fun x : F.InfinitePath (none, s) => x.states) ∧
              Measure.map (fun x : InfinitePath M s => x.encode) (μ s) =
                Measure.map (fun x : F.InfinitePath (none, s) => x.states)
                  (F.pathMeasure (none, s))) := by
  refine ⟨⟨fun h ↦ ?_, ?_⟩, ⟨fun h ↦ ?_, ?_⟩, inducedChain M σ, rfl, fun _ ↦ rfl,
    fun _ _ _ _ h ↦ stepMass_of_isExtension σ h, fun _ _ h ↦ stepMass_of_not σ h,
    fun s ↦ decodePath σ s,
    fun s ↦ Measure.map (decodePath σ s) ((inducedChain M σ).pathMeasure (root M s)),
    fun s ↦ ⟨measurable_decodePath σ s, states_val σ s, rfl, inferInstance,
      map_decodePath_cylinder σ s⟩,
    fun hσ ↦ ⟨quotientChain M σ, rfl, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun s ↦ ⟨measurable_encode s, measurable_states _ _, map_encode σ hσ s⟩⟩⟩
  · refine ⟨fun ρ ↦ (h ρ).choose, fun ρ ↦ σ.admissible ρ _ ?_, fun ρ ↦ (h ρ).choose_spec⟩
    rw [(h ρ).choose_spec, PMF.pure_apply_self]
    exact one_pos
  · rintro ⟨d, -, hd⟩ ρ
    exact ⟨d ρ, hd ρ⟩
  · exact ⟨fun s ↦ σ.actionLaw (root M s), fun s a ha ↦ σ.admissible (root M s) a ha,
      fun ρ ↦ h ρ (root M ρ.last) rfl⟩
  · rintro ⟨policy, -, hp⟩ ρ η hρη
    rw [hp ρ, hp η, hρη]

end Cslib.Probabilistic.MarkovDecisionProcessWanted
