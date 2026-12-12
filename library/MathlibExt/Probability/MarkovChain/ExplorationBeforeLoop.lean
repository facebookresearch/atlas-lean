/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteMarkovChainConstruction
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.NormNum

/-!
# Exploring a Markov chain with a table of frozen arrows

Stopping includes the step into a root or back into a visited vertex. Until then each
transition uses a different row of the table of independent successors. No global forest
condition is imposed on that table, and after a repeat it is not a Markov path simulator.
-/

noncomputable section

namespace ProbabilityTheory.FirstLoop

open MeasureTheory Filter Function Finset
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.MarkovChainConstruction
open scoped ENNReal

variable {S : Type*} [Finite S] [DecidableEq S]

private abbrev alarm (R : Finset S) (z : ℕ → S) (k : ℕ) := z k ∈ R ∨ ∃ j : Fin k, z j = z k

omit [DecidableEq S] in
private lemma exists_alarm (R : Finset S) (z : ℕ → S) : ∃ k, alarm R z k := by
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite z
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨j, Or.inr ⟨⟨i, h⟩, eq⟩⟩
  · exact ⟨i, Or.inr ⟨⟨j, h⟩, eq.symm⟩⟩

/-- **First boundary hit or loop.** Along a sequence of states, stop at the first time the
current state is a root or has appeared strictly earlier. The initial time is included.

Source: J. Pitman and W. Tang, *Tree formulas, mean first passage times and Kemeny's constant
of a Markov chain*, [§5, (5.2)–(5.3), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22). -/
public def stop (R : Finset S) (z : ℕ → S) : ℕ :=
  Nat.find (show ∃ k : ℕ, z k ∈ R ∨ ∃ j : Fin k, z j = z k from exists_alarm R z)

/-- **Trace including the stopping step.** Record the stopping time $k$ and the ordered
states at times $0,\ldots,k$. The final coordinate distinguishes a root hit from a loop
and, in the latter case, identifies the repeated state.

Source: defined here for the stopped exploration in Pitman and Tang,
[§5, (5.2)–(5.3), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22). -/
@[expose] public def trace (R : Finset S) (z : ℕ → S) : Σ k : ℕ, Fin (k + 1) → S :=
  ⟨stop R z, fun i ↦ z i⟩

private abbrev cyl {Ω : Type*} (X : ℕ → Ω → S) {k : ℕ} (y : Fin (k + 1) → S) : Set Ω :=
  {ω | ∀ i : Fin (k + 1), X i ω = y i}

private abbrev fresh {k : ℕ} (y : Fin (k + 1) → S) := fun i : Fin k ↦ y i.castSucc
private abbrev valid (R : Finset S) {k : ℕ} (y : Fin (k + 1) → S) :=
  (∀ i : Fin k, fresh y i ∉ R) ∧ Injective (fresh y) ∧
    (y (Fin.last k) ∈ R ∨ ∃ i : Fin k, fresh y i = y (Fin.last k))

private lemma stop_iff (R : Finset S) (z : ℕ → S) (k : ℕ) :
    stop R z = k ↔ valid R (fun i : Fin (k + 1) ↦ z i) := by
  constructor
  · intro e
    have before (j : Fin k) : ¬ alarm R z j := Nat.find_min (exists_alarm R z) (e ▸ j.isLt)
    refine ⟨fun i h ↦ before i (Or.inl h), ?_, e ▸ Nat.find_spec (exists_alarm R z)⟩
    intro i j eq; by_contra ne; rcases lt_or_gt_of_ne ne with h | h
    · exact before j (Or.inr ⟨⟨i, h⟩, eq⟩)
    · exact before i (Or.inr ⟨⟨j, h⟩, eq.symm⟩)
  · rintro ⟨out, inj, last⟩; apply le_antisymm (Nat.find_min' (exists_alarm R z) last)
    by_contra! h
    let j : Fin k := ⟨stop R z, h⟩
    rcases (Nat.find_spec (exists_alarm R z)) with r | ⟨i, hi⟩
    · exact out j r
    · have e : (⟨i, i.isLt.trans h⟩ : Fin k) = j := inj hi
      exact i.isLt.ne (congrArg Fin.val e)

private lemma trace_iff (R : Finset S) (z : ℕ → S) {k : ℕ} (y : Fin (k + 1) → S) :
    trace R z = ⟨k, y⟩ ↔ valid R y ∧ ∀ i : Fin (k + 1), z i = y i := by
  constructor
  · intro eq; have t : stop R z = k := congrArg Sigma.fst eq; subst k
    have v := (stop_iff R z (stop R z)).mp rfl
    have h : (fun i : Fin (stop R z + 1) ↦ z i) = y := Sigma.mk.inj_iff.mp eq |>.2 |> eq_of_heq
    exact ⟨h ▸ v, fun i ↦ congrFun h i⟩
  · rintro ⟨ok, cy⟩; have e := funext cy
    have t := (stop_iff R z k).mpr (e ▸ ok)
    unfold trace; cases t; exact congrArg (Sigma.mk _) e

/-- **Recognizing a stopped word.** The time and states equal a proposed word when the
trajectory agrees through its last coordinate, the departures are distinct nonroots, and
the last state is in the boundary or repeats a departure. No transition beyond the last
coordinate is inspected.

Source: explicit finite-word criterion for Pitman and Tang,
[§5, p. 22](https://arxiv.org/pdf/1603.09017v3#page=22). -/
public theorem trace_eq_iff (R : Finset S) (z : ℕ → S) {k : ℕ} (y : Fin (k + 1) → S) :
    trace R z = ⟨k, y⟩ ↔ (∀ i : Fin k, y i.castSucc ∉ R) ∧
      Injective (fun i : Fin k ↦ y i.castSucc) ∧
      (y (Fin.last k) ∈ R ∨ ∃ i : Fin k, y i.castSucc = y (Fin.last k)) ∧
      ∀ i : Fin (k + 1), z i = y i := by
  rw [trace_iff]; exact and_assoc.trans (and_congr_right fun _ ↦ and_assoc)

omit [Finite S] [DecidableEq S] in
private lemma meas_prefix {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S]
    {X : ℕ → Ω → S} (hm : ∀ i, Measurable (X i)) {k : ℕ} (y : Fin (k + 1) → S) :
    MeasurableSet (cyl X y) := by
  rw [show cyl X y = ((fun ω (i : Fin (k + 1)) ↦ X i ω) ⁻¹' {y}) by ext; simp [cyl, funext_iff]]
  exact (Measurable.of_eval fun i : Fin (k + 1) ↦ hm i) (measurableSet_singleton _)

private lemma meas_trace {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S]
    (R : Finset S) {X : ℕ → Ω → S} (hm : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ trace R (fun i ↦ X i ω)) := by
  classical
  apply measurable_to_countable'; rintro ⟨k, y⟩
  have e : (fun ω ↦ trace R (fun i ↦ X i ω)) ⁻¹' {⟨k, y⟩} = if valid R y then cyl X y else ∅ := by
    by_cases h : valid R y
    · rw [ite_eq_left h]; ext ω; exact (trace_iff ..).trans (and_iff_right h)
    · rw [ite_eq_right h]
      exact Set.eq_empty_iff_forall_notMem.mpr (fun ω e ↦ h ((trace_iff ..).mp e).1)
  rw [e]; split <;> simp [meas_prefix hm]

/-- **Termination bound for loop-stopped exploration.** At most one step departs from each nonroot
vertex, so the number of steps is at most the number of nonroots. The bound does not assume
irreducibility or accessible roots.

Source: derived here for the stopping rule in Pitman and Tang,
[§5, p. 22](https://arxiv.org/pdf/1603.09017v3#page=22). -/
public theorem stop_le_card_compl [Fintype S] (R : Finset S) (z : ℕ → S) : stop R z ≤ Rᶜ.card := by
  obtain ⟨out, inj, _⟩ := (stop_iff R z _).mp rfl
  let e (i : Fin (stop R z)) : ↥(Rᶜ) := ⟨z i, mem_compl.mpr (out i)⟩
  have ie : Injective e := fun _ _ h ↦ inj (congrArg Subtype.val h)
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective e ie

omit [Finite S] [DecidableEq S] in
private lemma orbit_cyl (s : S) {k : ℕ} (y : Fin (k + 1) → S) (f : S → S) :
    (∀ i : Fin (k + 1), f^[i.val] s = y i) ↔
      s = y 0 ∧ ∀ i : Fin k, f (fresh y i) = y i.succ := by
  constructor
  · intro h; refine ⟨h 0, fun i ↦ ?_⟩; change f (y i.castSucc) = _
    rw [← h i.castSucc, ← h i.succ]; exact (iterate_succ_apply' ..).symm
  · rintro ⟨a, step⟩ i; induction i using Fin.induction with
    | zero => exact a
    | succ i ih => rw [Fin.val_succ, iterate_succ_apply', ← step i]; exact congrArg f ih

section Chain

variable {M : ℕ}

/-- **Frozen independent successor table.** At every state $v$, choose the entry $f(v)$
from row $P(v,\cdot)$ independently. These choices are made once, including unused rows;
their product law does not condition on the absence of cycles.

Source: the independent-edge interpretation of Pitman and Tang,
[*Tree formulas, mean first passage times and Kemeny's constant of a Markov chain*,
§5, (5.2)–(5.3), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22), with all cycle weights one. -/
public abbrev tableLaw (P : StochasticMatrix M) : Measure (Fin (M + 1) → Fin (M + 1)) :=
  Measure.pi (fun v ↦ finiteChainKernel P v)

private lemma row (P : StochasticMatrix M) (a b : Fin (M + 1)) :
    finiteChainKernel P a {b} = ENNReal.ofReal (P.prob a b) := by
  simpa using finiteChainKernel_apply P a {b}

private abbrev factor (P : StochasticMatrix M) {k : ℕ} (y : Fin (k + 1) → Fin (M + 1)) :=
  ∏ i : Fin k, ENNReal.ofReal (P.prob (fresh y i) (y i.succ))

private lemma frozen_cylinder (P : StochasticMatrix M) (s : Fin (M + 1)) {k : ℕ}
    (y : Fin (k + 1) → Fin (M + 1)) (inj : Injective (fresh y)) :
    tableLaw P (cyl (fun n f ↦ f^[n] s) y) = if s = y 0 then factor P y else 0 := by
  classical
  by_cases h : s = y 0
  · rw [ite_eq_left h]
    let ev i (f : Fin (M + 1) → Fin (M + 1)) := f (fresh y i)
    have ind : iIndepFun ev (tableLaw P) :=
      (iIndepFun_pi (μ := fun v ↦ finiteChainKernel P v) (X := fun _ ↦ id)
        (fun _ ↦ aemeasurable_id)).precomp inj
    have eq : cyl (fun n f ↦ f^[n] s) y = ⋂ i ∈ univ, ev i ⁻¹' {y i.succ} := by
      ext f; change (∀ i : Fin (k + 1), f^[i.val] s = y i) ↔ _; rw [orbit_cyl]; simp [h, ev]
    rw [eq, ind.measure_inter_preimage_eq_mul _ (fun i _ ↦ measurableSet_singleton (y i.succ))]
    apply prod_congr rfl; intro i _
    exact ((measurePreserving_eval (fun v ↦ finiteChainKernel P v) (fresh y i)).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet).trans (row P _ _)
  · rw [ite_eq_right h, show cyl (fun n f ↦ f^[n] s) y = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      (fun f mem ↦ h ((orbit_cyl s y f).mp mem).1), measure_empty]

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin (M + 1)} {P : StochasticMatrix M} {ℱ : Filtration ℕ m}

private lemma chain_step (mc : IsFiniteMarkovChain X P ℱ μ) {k : ℕ} (y : Fin (k + 1) → Fin (M + 1))
    (b : Fin (M + 1)) : μ.real (cyl X y ∩ X (k + 1) ⁻¹' {b}) =
      μ.real (cyl X y) * P.prob (y (Fin.last k)) b := by
  let C := cyl X y
  let E := X (k + 1) ⁻¹' {b}
  have hmE : MeasurableSet E := ((mc.adapted _).mono (ℱ.le _) le_rfl) (measurableSet_singleton b)
  have hmC : MeasurableSet[ℱ k] C := by
    have eq : C = ⋂ i : Fin (k + 1), X i ⁻¹' {y i} := by ext; simp [C, cyl]
    rw [eq]; exact MeasurableSet.iInter fun i ↦
      (mc.adapted i).mono (ℱ.mono (Nat.le_of_lt_succ i.isLt)) le_rfl (measurableSet_singleton _)
  let F (ω : Ω) : ℝ := if X (k + 1) ω = b then 1 else 0
  have bEq : F = E.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω; by_cases h : X (k + 1) ω = b <;> simp [F, E, h]
  have fi : Integrable F μ := bEq ▸ (integrable_const 1).indicator hmE
  have Ce : ∫ ω in C, F ω ∂μ = μ.real (C ∩ E) := by
    rw [bEq, integral_indicator hmE, Measure.restrict_restrict hmE, integral_const]
    simp [Set.inter_comm]
  change μ.real (C ∩ E) = _; rw [← Ce, ← setIntegral_condExp (ℱ.le k) fi hmC]
  have eq : ∀ᵐ ω ∂μ.restrict C, (μ[F | ℱ k]) ω = P.prob (y (Fin.last k)) b := by
    filter_upwards [ae_restrict_of_ae (mc.markov_prop k b),
      ae_restrict_mem (ℱ.le k _ hmC)] with ω he hc
    exact he.trans (congrArg (fun a ↦ P.prob a b) (hc (Fin.last k)))
  rw [integral_congr_ae eq]; simp [C]

private lemma chain_cylinder (mc : IsFiniteMarkovChain X P ℱ μ) {s : Fin (M + 1)}
    (start : ∀ᵐ ω ∂μ, X 0 ω = s) {k : ℕ} (y : Fin (k + 1) → Fin (M + 1)) :
    μ (cyl X y) = if s = y 0 then factor P y else 0 := by
  classical
  induction k with
  | zero =>
    have eq : cyl X y =ᵐ[μ] (if s = y 0 then Set.univ else ∅) := by
      filter_upwards [start] with ω h; by_cases e : s = y 0 <;> simp [Fin.forall_fin_one, h, e]
    rw [measure_congr eq]; by_cases e : s = y 0 <;> simp [factor, e]
  | succ k ih =>
    let p : Fin (k + 1) → Fin (M + 1) := fun i ↦ y i.castSucc
    have split : cyl X y = cyl X p ∩ X (k + 1) ⁻¹' {y (Fin.last (k + 1))} := by
      ext ω; simp [cyl, Fin.forall_fin_succ', p]
    have H := chain_step mc p (y (Fin.last (k + 1)))
    have prob := congrArg ENNReal.ofReal H
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_mul measureReal_nonneg,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ih p] at prob
    rw [split, prob]; by_cases e : s = y 0 <;>
      simp [p, factor, fresh, Fin.prod_univ_castSucc, e, -Fin.castSucc_succ, Fin.succ_castSucc]

private instance traceSingleton :
    MeasurableSingletonClass (Σ k : ℕ, Fin (k + 1) → Fin (M + 1)) := by
  constructor; intro x; apply MeasurableSpace.measurableSet_iInf.mpr; intro i
  change MeasurableSet (Sigma.mk i ⁻¹' {x})
  exact (Set.to_countable _).measurableSet

private lemma fiber {A : Type*} (R : Finset (Fin (M + 1))) (Z : ℕ → A → Fin (M + 1)) {k : ℕ}
    (y : Fin (k + 1) → Fin (M + 1)) (ok : valid R y) :
    (fun ω ↦ trace R (fun i ↦ Z i ω)) ⁻¹' {⟨k, y⟩} = cyl Z y := by
  ext ω; exact (trace_iff ..).trans (and_iff_right ok)

private lemma empty_fiber {A : Type*} (R : Finset (Fin (M + 1))) (Z : ℕ → A → Fin (M + 1)) {k : ℕ}
    (y : Fin (k + 1) → Fin (M + 1)) (bad : ¬ valid R y) :
    (fun ω ↦ trace R (fun i ↦ Z i ω)) ⁻¹' {⟨k, y⟩} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr (fun _ h ↦ bad ((trace_iff ..).mp h).1)

/-- **Distribution of the entire stopped Markov trace.** Start at $s$ and include the
first step that hits $R$ or revisits a state. The joint distribution of the stopping time
and every state up to and including that step is unchanged if the chain follows a single
frozen table of independent successors instead of making new draws at each step.

Source: proved here in full path-law form for the exploration of Pitman and Tang,
[§5, (5.2)–(5.3), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22),
which give endpoint probabilities. -/
public theorem map_trace_eq (mc : IsFiniteMarkovChain X P ℱ μ) {s : Fin (M + 1)}
    (start : ∀ᵐ ω ∂μ, X 0 ω = s) (R : Finset (Fin (M + 1))) :
    μ.map (fun ω ↦ trace R (fun i ↦ X i ω)) =
      (tableLaw P).map (fun f ↦ trace R (fun i ↦ f^[i] s)) := by
  classical
  have hm n := (mc.adapted n).mono (ℱ.le _) le_rfl
  have mf := measurable_of_countable (fun f : Fin (M + 1) → Fin (M + 1) ↦ trace R (fun i ↦ f^[i] s))
  apply Measure.ext_of_singleton; rintro ⟨k, y⟩
  rw [Measure.map_apply (meas_trace R hm) (measurableSet_singleton _),
    Measure.map_apply mf (measurableSet_singleton _)]
  by_cases ok : valid R y
  · rw [fiber _ _ _ ok, fiber _ _ _ ok, chain_cylinder mc start y, frozen_cylinder P s y ok.2.1]
  · rw [empty_fiber _ _ _ ok, empty_fiber _ _ _ ok, measure_empty, measure_empty]

/-- **Probability of an individual stopped word.** A word $y_0,\ldots,y_k$ must start
at the specified vertex, its first $k$ entries must be distinct nonroots, and its last
entry must be a root or one of the preceding entries. For a word satisfying these conditions
the mass is the product of the $k$ transition entries; it is zero for every other word.
A structurally valid word can still have zero mass if a transition has probability zero.

Source: the stopped-word refinement is derived here from Pitman and Tang,
[§5, (5.2)–(5.3), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22). -/
public theorem trace_atom (mc : IsFiniteMarkovChain X P ℱ μ) {s : Fin (M + 1)}
    (start : ∀ᵐ ω ∂μ, X 0 ω = s) (R : Finset (Fin (M + 1))) {k : ℕ}
    (y : Fin (k + 1) → Fin (M + 1)) :
    μ {ω | trace R (fun i ↦ X i ω) = ⟨k, y⟩} =
      if s = y 0 ∧ (∀ i : Fin k, y i.castSucc ∉ R) ∧ Injective (fun i : Fin k ↦ y i.castSucc) ∧
        (y (Fin.last k) ∈ R ∨ ∃ i : Fin k, y i.castSucc = y (Fin.last k))
      then ∏ i : Fin k, ENNReal.ofReal (P.prob (y i.castSucc) (y i.succ)) else 0 := by
  classical
  change _ = if s = y 0 ∧ valid R y then factor P y else 0
  by_cases ok : valid R y
  · rw [show {ω | trace R (fun i ↦ X i ω) = ⟨k, y⟩} = _ from fiber _ _ _ ok,
      chain_cylinder mc start y]
    by_cases e : s = y 0
    · exact (ite_eq_left e).trans (ite_eq_left (And.intro e ok)).symm
    · exact (ite_eq_right e).trans (ite_eq_right (fun h ↦ e h.1)).symm
  · rw [show {ω | trace R (fun i ↦ X i ω) = ⟨k, y⟩} = ∅ from empty_fiber _ _ _ ok,
      measure_empty]; simp [ok]

/-- **When a frozen stopped word has positive mass.** The word must start at the seed,
leave distinct nonroots, end in a root or a repeat, and use only positive-probability
transitions. These conditions suffice as well. For a word of length one there are no
transition factors to check.

Source: derived here from the independent assignments in Pitman and Tang,
[§5, (5.2)–(5.3), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22). -/
public theorem table_trace_pos_iff (P : StochasticMatrix M) (s : Fin (M + 1))
    (R : Finset (Fin (M + 1))) {k : ℕ} (y : Fin (k + 1) → Fin (M + 1)) :
    0 < tableLaw P {f | trace R (fun i ↦ f^[i] s) = ⟨k, y⟩} ↔
      (s = y 0 ∧ (∀ i : Fin k, y i.castSucc ∉ R) ∧ Injective (fun i : Fin k ↦ y i.castSucc) ∧
        (y (Fin.last k) ∈ R ∨ ∃ i : Fin k, y i.castSucc = y (Fin.last k))) ∧
      ∀ i : Fin k, 0 < P.prob (y i.castSucc) (y i.succ) := by
  classical
  change 0 < _ ↔ (s = y 0 ∧ valid R y) ∧ _
  by_cases ok : valid R y
  · rw [show {f | trace R (fun i ↦ f^[i] s) = ⟨k, y⟩} = _ from fiber _ _ _ ok,
      frozen_cylinder P s y ok.2.1]
    by_cases start : s = y 0
    · rw [ite_eq_left start, and_iff_right (And.intro start ok), pos_iff_ne_zero]
      simp only [factor, fresh, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
        ENNReal.ofReal_ne_zero_iff]
    · simp [start]
  · rw [show {f | trace R (fun i ↦ f^[i] s) = ⟨k, y⟩} = ∅ from empty_fiber _ _ _ ok, measure_empty]
    simp [ok]

/-- **Changing a successor after a revisit separates the two path laws.** Suppose a word
starts at $s$ and asks for two different successors on departures from one state. Its
probability under one frozen table is zero. In the Markov chain its probability is the
usual product, which can be strictly positive. These probabilities refer to the full word,
not a word truncated at the first repeated state.

Source: derived here to delimit the stopped exploration in Pitman and Tang,
[§5, p. 22](https://arxiv.org/pdf/1603.09017v3#page=22). -/
public theorem inconsistent_continuation (mc : IsFiniteMarkovChain X P ℱ μ) {s : Fin (M + 1)}
    (start : ∀ᵐ ω ∂μ, X 0 ω = s) {k : ℕ} (y : Fin (k + 1) → Fin (M + 1)) (hs : y 0 = s)
    (i j : Fin k) (same : y i.castSucc = y j.castSucc) (different : y i.succ ≠ y j.succ) :
    tableLaw P {f | ∀ t : Fin (k + 1), f^[t.val] s = y t} = 0 ∧
      μ {ω | ∀ t : Fin (k + 1), X t ω = y t} =
        ∏ t : Fin k, ENNReal.ofReal (P.prob (y t.castSucc) (y t.succ)) := by
  have empty : {f : Fin (M + 1) → Fin (M + 1) | ∀ t : Fin (k + 1), f^[t.val] s = y t} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr; intro f h
    have step := ((orbit_cyl s y f).mp h).2
    exact different ((step i).symm.trans ((congrArg f same).trans (step j)))
  exact ⟨empty ▸ measure_empty, (chain_cylinder mc start y).trans (ite_eq_left hs.symm)⟩

end Chain

private abbrev rootedNext (R : Finset S) (f : S → S) (x : S) := if x ∈ R then x else f x

omit [Finite S] in
private lemma agree_until (R : Finset S) (f : S → S) (x : S) {k : ℕ}
    (h : ∀ m < k, f^[m] x ∉ R) : (rootedNext R f)^[k] x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply' f,
      ih (fun m hm ↦ h m (hm.trans (Nat.lt_succ_self _)))]
    exact ite_eq_right (h k (Nat.lt_succ_self k))

private lemma endpoint_root (R : Finset S) (f : S → S) (s : S) {b : S} (hb : b ∈ R) :
    f^[stop R (fun i ↦ f^[i] s)] s = b ↔ ∃ k : ℕ, (rootedNext R f)^[k] s = b := by
  let z (i : ℕ) := f^[i] s
  let t := stop R z
  obtain ⟨out, inj, last⟩ := (stop_iff R z t).mp rfl
  have before (m) (hm : m < t) : z m ∉ R := out ⟨m, hm⟩
  have same (j) (hj : j ≤ t) : (rootedNext R f)^[j] s = z j :=
    agree_until R f s (fun m hm ↦ before m (hm.trans_le hj))
  constructor
  · intro h; exact ⟨t, (same t le_rfl).trans h⟩
  · rintro ⟨k, hk⟩
    have le : t ≤ k := by
      by_contra! lt; exact before k lt (by rwa [← same k lt.le, hk])
    by_cases r : z t ∈ R
    · have fixed : rootedNext R f (z t) = z t := ite_eq_left r
      have H := hk
      rw [← Nat.sub_add_cancel le, iterate_add_apply, same t le_rfl, iterate_fixed fixed] at H
      exact H
    · obtain ⟨i, hi⟩ := last.resolve_left r
      let visited := univ.image (fun j : Fin t ↦ z j)
      have v0 : s ∈ visited := mem_image_of_mem (fun j : Fin t ↦ z j)
        (mem_univ (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin t))
      have closed (a) (ha : a ∈ visited) : rootedNext R f a ∈ visited := by
        obtain ⟨j, _, rfl⟩ := mem_image.mp ha; rw [rootedNext, ite_eq_right (before _ j.isLt)]
        change f (f^[j.val] s) ∈ visited; rw [← iterate_succ_apply' f j.val s]
        by_cases eq : j.val.succ = t
        · rw [eq]; change z t ∈ visited; change z i = z t at hi
          rw [← hi]; exact mem_image_of_mem (fun j : Fin t ↦ z j) (mem_univ i)
        · exact mem_image_of_mem (fun j : Fin t ↦ z j) (mem_univ (⟨j.val + 1, by omega⟩ : Fin t))
      have all (n : ℕ) : (rootedNext R f)^[n] s ∈ visited := by
        induction n with
        | zero => exact v0
        | succ n ih => exact (iterate_succ_apply' ..).symm ▸ closed _ ih
      obtain ⟨j, _, jb⟩ := mem_image.mp (hk ▸ all k); exact (before _ j.isLt (jb ▸ hb)).elim

section Weights
variable {M : ℕ}

private lemma last_law (P : StochasticMatrix M) (s : Fin (M + 1)) (R : Finset (Fin (M + 1)))
    (A : Set (Fin (M + 1))) :
    markovChainMeasure (finiteChainKernel P) (Measure.dirac s) {z | z (stop R z) ∈ A} =
      tableLaw P {f | f^[stop R (fun i ↦ f^[i] s)] s ∈ A} := by
  let E := {q : Σ k : ℕ, Fin (k + 1) → Fin (M + 1) | q.2 (Fin.last q.1) ∈ A}
  have H := map_trace_eq (isFiniteMarkovChain_markovChainMeasure P s)
    (ae_eval_zero_markovChainMeasure P s) R
  have e := congrArg (fun ν : Measure (Σ k : ℕ, Fin (k + 1) → Fin (M + 1)) ↦ ν E) H
  rw [Measure.map_apply (meas_trace R (fun i ↦ measurable_pi_apply i)) E.to_countable.measurableSet,
    Measure.map_apply (measurable_of_countable _) E.to_countable.measurableSet] at e
  exact e

private lemma sum_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (P : StochasticMatrix M)
    (v : ι → Fin (M + 1))
    (C : Set (ι → Fin (M + 1))) [DecidablePred (· ∈ C)] :
    Measure.pi (fun a ↦ finiteChainKernel P (v a)) C =
      ∑ f, if f ∈ C then ∏ a, ENNReal.ofReal (P.prob (v a) (f a)) else 0 := by
  classical
  let Q := Measure.pi (fun a ↦ finiteChainKernel P (v a))
  have split : Q C = ∑ f ∈ C.toFinset, Q {f} := by simp
  rw [show Measure.pi (fun a ↦ finiteChainKernel P (v a)) C = _ from split, ← sum_filter]
  apply sum_congr (by ext; simp); intro f _; simp [Q, Measure.pi_singleton, row]

/-- **Boundary-hit formula before the first loop.** For a given root $b$, the probability
that the canonical Markov chain stops at $b$ equals the sum of the product weights of
successor assignments whose orbit reaches $b$ when the boundary is made absorbing.
Cycles not reached from the starting state are allowed. Root rows may be integrated out:
summing over their unused choices contributes one.

Source: Pitman and Tang, [§5, (5.2), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22),
with all cycle-selection weights equal to one. -/
public theorem root_before_loop (P : StochasticMatrix M) (s : Fin (M + 1))
    (R : Finset (Fin (M + 1))) {b : Fin (M + 1)} (hb : b ∈ R) :
    let μ := markovChainMeasure (finiteChainKernel P) (Measure.dirac s)
    μ {z | z (stop R z) = b} = ∑ f : Fin (M + 1) → Fin (M + 1),
      if ∃ k : Fin (Rᶜ.card + 1), (fun a ↦ if a ∈ R then a else f a)^[k.val] s = b
      then ∏ a, ENNReal.ofReal (P.prob a (f a)) else 0 := by
  classical
  dsimp only
  have e := last_law P s R {b}
  refine e.trans ((sum_rows P id _).trans ?_)
  apply sum_congr rfl; intro f _
  let z (i : ℕ) := f^[i] s
  let t := stop R z
  have out := ((stop_iff R z t).mp rfl).1
  split <;> rename_i h
  · have same := agree_until R f s (k := t) (fun i hi ↦ out ⟨i, hi⟩)
    exact (ite_eq_left ⟨⟨t, Nat.lt_succ_of_le (stop_le_card_compl R z)⟩, same.trans h⟩).symm
  · exact (ite_eq_right (fun ⟨k, e⟩ ↦ h ((endpoint_root R f s hb).mpr ⟨k, e⟩))).symm

/-- **Hit the boundary before a loop.** The probability of ever reaching $R$ along a
prefix with no repeated states equals the total product weight of the successor tables
whose orbit reaches $R$. Equivalently one may sum just over tables for the nonroot rows:
the boundary successors cannot affect first entry. This includes empty and full boundaries.

Source: Pitman and Tang, [§5, (5.3), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22),
for cycle-selection weights one. -/
public theorem boundary_before_loop (P : StochasticMatrix M) (s : Fin (M + 1))
    (R : Finset (Fin (M + 1))) :
    let μ := markovChainMeasure (finiteChainKernel P) (Measure.dirac s)
    μ {z | ∃ k : ℕ, z k ∈ R ∧ Injective (fun i : Fin (k + 1) ↦ z i)} =
      ∑ f : Fin (M + 1) → Fin (M + 1), if ∃ k : Fin (Rᶜ.card + 1), f^[k.val] s ∈ R
        then ∏ a, ENNReal.ofReal (P.prob a (f a)) else 0 := by
  classical
  let μ := markovChainMeasure (finiteChainKernel P) (Measure.dirac s)
  have point (z : ℕ → Fin (M + 1)) : z (stop R z) ∈ R ↔
      ∃ k : ℕ, z k ∈ R ∧ Injective (fun i : Fin (k + 1) ↦ z i) := by
    let t := stop R z
    obtain ⟨out, inj, last⟩ := (stop_iff R z t).mp rfl
    constructor
    · intro root; refine ⟨t, root, ?_⟩; intro a b e
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rfl
      · next b => change z t = z b at e; exact (out b (show z b ∈ R by rwa [← e])).elim
      · next a => change z a = z t at e; exact (out a (show z a ∈ R by rwa [e])).elim
      · next a b => exact congrArg Fin.castSucc (inj e)
    · rintro ⟨k, hk, uniq⟩; have le : t ≤ k := Nat.find_min' (exists_alarm R z) (Or.inl hk)
      rcases last with hit | ⟨i, e⟩
      · exact hit
      · let a : Fin (k + 1) := ⟨i, i.isLt.trans_le (le.trans (Nat.le_succ _))⟩
        let b : Fin (k + 1) := ⟨t, Nat.lt_succ_of_le le⟩
        have h : a = b := uniq e
        exact (i.isLt.ne (congrArg Fin.val h)).elim
  have e := last_law P s R (R : Set (Fin (M + 1)))
  have eq (f : Fin (M + 1) → Fin (M + 1)) : f^[stop R (fun i ↦ f^[i] s)] s ∈ R ↔
      ∃ k : ℕ, f^[k] s ∈ R := by
    constructor
    · intro h; exact ⟨_, h⟩
    · intro hit; let k := Nat.find hit
      have hk : f^[k] s ∈ R := Nat.find_spec hit
      have same := agree_until R f s (k := k) (fun m hm ↦ Nat.find_min hit hm)
      exact (endpoint_root R f s hk).mpr ⟨k, same⟩ ▸ hk
  change μ _ = _
  rw [show {z : ℕ → Fin (M + 1) | ∃ k : ℕ, z k ∈ R ∧ Injective (fun i : Fin (k + 1) ↦ z i)} =
    {z | z (stop R z) ∈ R} from Set.ext fun z ↦ (point z).symm]
  refine e.trans ((sum_rows P id _).trans (sum_congr rfl (fun f _ ↦ ?_)))
  split <;> rename_i h
  · exact (ite_eq_left ⟨⟨_, Nat.lt_succ_of_le (stop_le_card_compl R (fun i ↦ f^[i] s))⟩, h⟩).symm
  · exact (ite_eq_right (fun ⟨k, e⟩ ↦ h ((eq f).mpr ⟨k, e⟩))).symm

private lemma subtable_map (P : StochasticMatrix M) (T : Finset (Fin (M + 1))) :
    (tableLaw P).map (fun f (a : T) ↦ f a) = Measure.pi (fun a : T ↦ finiteChainKernel P a) := by
  have ind : iIndepFun (fun a (f : Fin (M + 1) → Fin (M + 1)) ↦ f a) (tableLaw P) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h := (ind.precomp (g := fun a : T ↦ a.val) Subtype.val_injective).map_fun_eq_pi_map
    (fun a ↦ (measurable_pi_apply a.val).aemeasurable)
  have E (a : T) : (tableLaw P).map (fun f ↦ f a.val) = finiteChainKernel P a :=
    (measurePreserving_eval (fun v ↦ finiteChainKernel P v) a.val).map_eq
  simpa only [E] using h

/-- **Root-hit sum with no outgoing choices at roots.** Sum over one successor for each
nonroot vertex only. Retain a table if its orbit, made absorbing at all roots, leads to
the chosen root. The sum of the resulting edge products is the probability that the
Markov chain stops at that root; other components may contain cycles.

Source: Pitman and Tang, [§5, (5.2), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22),
with cycle weights one, where the total assignment weight is one for stochastic rows. -/
public theorem root_before_loop_nonroot_sum (P : StochasticMatrix M) (s : Fin (M + 1))
    (R : Finset (Fin (M + 1))) {b : Fin (M + 1)} (hb : b ∈ R) :
    let μ := markovChainMeasure (finiteChainKernel P) (Measure.dirac s)
    let extend (f : ↥(Rᶜ) → Fin (M + 1)) (a : Fin (M + 1)) :=
      if h : a ∈ R then a else f ⟨a, mem_compl.mpr h⟩
    μ {z | z (stop R z) = b} = ∑ f : ↥(Rᶜ) → Fin (M + 1),
      if ∃ k : Fin (Rᶜ.card + 1), (extend f)^[k.val] s = b
      then ∏ a : ↥(Rᶜ), ENNReal.ofReal (P.prob a (f a)) else 0 := by
  classical
  dsimp only
  let T := Rᶜ
  let extend (g : T → Fin (M + 1)) a := if h : a ∈ R then a else g ⟨a, mem_compl.mpr h⟩
  let test := {g : T → Fin (M + 1) | ∃ k : Fin (Rᶜ.card + 1), (extend g)^[k.val] s = b}
  let restrict (f : Fin (M + 1) → Fin (M + 1)) (a : T) := f a
  have ext_eq (f : Fin (M + 1) → Fin (M + 1)) : extend (restrict f) = rootedNext R f := by
    funext a; by_cases h : a ∈ R <;> simp [extend, restrict, rootedNext, h]
  have E := root_before_loop P s R hb
  have C : (tableLaw P) (restrict ⁻¹' test) = _ := sum_rows P id (restrict ⁻¹' test)
  have base : markovChainMeasure (finiteChainKernel P) (Measure.dirac s) {z | z (stop R z) = b} =
      (tableLaw P) (restrict ⁻¹' test) := by
    rw [C, E]; apply sum_congr rfl; intro f _
    by_cases ok : ∃ k : Fin (Rᶜ.card + 1), (rootedNext R f)^[k.val] s = b
    · have h : f ∈ restrict ⁻¹' test := by
        change ∃ k : Fin (Rᶜ.card + 1), _; simpa only [ext_eq] using ok
      rw [ite_eq_left h, ite_eq_left ok]; rfl
    · have h : f ∉ restrict ⁻¹' test := by
        change ¬ ∃ k : Fin (Rᶜ.card + 1), _; simpa only [ext_eq] using ok
      rw [ite_eq_right h, ite_eq_right ok]
  rw [base, ← Measure.map_apply (measurable_of_countable restrict) test.to_countable.measurableSet,
    show (tableLaw P).map restrict = _ from subtable_map P T]
  exact sum_rows P (fun a : T ↦ a.val) test

/-- **Unqueried successors retain their whole joint law.** Condition on any positive-mass
stopped word. The entries of the frozen table at any set of vertices not used as departures
still have their original independent row laws. A newly reached root is not a departure.

Source: derived here from the independent-row exploration underlying Pitman and Tang,
[§5, (5.2)–(5.3), p. 22](https://arxiv.org/pdf/1603.09017v3#page=22). -/
public theorem unqueried_given_trace (P : StochasticMatrix M) (s : Fin (M + 1))
    (R : Finset (Fin (M + 1))) {k : ℕ} (y : Fin (k + 1) → Fin (M + 1)) (T : Finset (Fin (M + 1)))
    (dis : Disjoint (univ.image (fun i : Fin k ↦ y i.castSucc)) T) :
    let E := {f : Fin (M + 1) → Fin (M + 1) | trace R (fun i ↦ f^[i] s) = ⟨k, y⟩}
    tableLaw P E ≠ 0 → ((tableLaw P)[|E]).map (fun f (a : T) ↦ f a) =
      Measure.pi (fun a : T ↦ finiteChainKernel P a) := by
  classical
  let Q := tableLaw P
  let D := univ.image (fresh y)
  let E := {f : Fin (M + 1) → Fin (M + 1) | trace R (fun i ↦ f^[i] s) = ⟨k, y⟩}
  let A := {g : D → Fin (M + 1) | valid R y ∧ s = y 0 ∧
    ∀ i : Fin k, g ⟨fresh y i, mem_image_of_mem _ (mem_univ i)⟩ = y i.succ}
  let onD (f : Fin (M + 1) → Fin (M + 1)) (a : D) := f a
  let onT (f : Fin (M + 1) → Fin (M + 1)) (a : T) := f a
  have pull : E = onD ⁻¹' A := by
    ext f; change trace R (fun i ↦ f^[i] s) = ⟨k, y⟩ ↔ _; rw [trace_iff, orbit_cyl]; rfl
  have ind : iIndepFun (fun a (f : Fin (M + 1) → Fin (M + 1)) ↦ f a) Q :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have : IsProbabilityMeasure Q := ind.isProbabilityMeasure
  have sep : IndepFun onD onT Q := ind.indepFun_finset D T dis (fun _ ↦ measurable_pi_apply _)
  have map : Q.map onT = Measure.pi (fun a : T ↦ finiteChainKernel P a) := subtable_map P T
  change Q E ≠ 0 → (Q[|E]).map onT = _; intro pos; ext C hc
  rw [Measure.map_apply (measurable_of_countable _) hc,
    cond_apply E.to_countable.measurableSet, pull,
    sep.measure_inter_preimage_eq_mul A C A.to_countable.measurableSet hc, ← pull, ← mul_assoc,
    ENNReal.inv_mul_cancel pos (measure_ne_top _ _), one_mul, ← map,
    Measure.map_apply (measurable_of_countable _) hc]

end Weights

end ProbabilityTheory.FirstLoop
