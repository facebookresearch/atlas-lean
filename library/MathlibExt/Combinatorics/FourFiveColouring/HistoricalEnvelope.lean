/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.FiniteNibble
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Independent bits for each label and round. Live sets may depend on the past. -/

@[expose] public section

namespace FourFiveColouring

namespace HistoricalEnvelope

open Finset FiniteNibble

/-- **Weight of the history of one label.** For a Boolean vector indexed by the finite set of
rounds, multiply $q_t$ over its true entries and $1-q_t$ over its false entries.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def column {I : Type*} [Fintype I] (q : I → ℝ) (v : I → Bool) : ℝ :=
  ∏ t, if v t then q t else 1 - q t

/-- **Product weight of a table of rounds.** For finite sets of labels and rounds, the table
weight is the product over labels of their individual history weights, formed from the same
sequence of round parameters $q_t$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def weight {I E : Type*} [Fintype I] [Fintype E] (q : I → ℝ)
    (ω : E → I → Bool) : ℝ := ∏ e, column q (ω e)

/-- **Union of all raw activations.** For the Boolean table $\omega$ the envelope contains exactly
the labels $e$ for which $\omega(e,t)$ is true at some round $t$. It does not require acceptance.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def envelope {I E : Type*} [Fintype I] [Fintype E] (ω : E → I → Bool) : Finset E :=
  univ.filter fun e => ω e ≠ fun _ => false

/-- **Marginal inclusion parameter of the envelope.** For a finite sequence of parameters $q_t$,
the envelope parameter is $1-\prod_t(1-q_t)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def rate {I : Type*} [Fintype I] (q : I → ℝ) := 1 - ∏ t, (1 - q t)

/-- **Nonnegativity of product table weights.** For finite label and round sets, if every
parameter satisfies $0\leq q_t\leq1$, then every Boolean table has nonnegative weight.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem weight_nonneg {I E : Type*} [Fintype I] [Fintype E] (q : I → ℝ)
    (hq₀ : ∀ t, 0 ≤ q t) (hq₁ : ∀ t, q t ≤ 1) (ω : E → I → Bool) : 0 ≤ weight q ω := by
  apply prod_nonneg
  intro e _
  apply prod_nonneg
  intro t _
  split <;> first | exact hq₀ t | linarith [hq₁ t]

private theorem column_sum {I : Type*} [Fintype I] [DecidableEq I] (q : I → ℝ) :
    ∑ v, column q v = 1 := by
  unfold column
  rw [← Fintype.prod_sum (fun (t : I) (b : Bool) => if b then q t else 1 - q t)]
  simp

private theorem column_hit {I : Type*} [Fintype I] [DecidableEq I] (q : I → ℝ) :
    (∑ v : I → Bool, if v = (fun _ => false) then 0 else column q v) = rate q := by
  classical
  let off : I → Bool := fun _ => false
  have eq (v : I → Bool) : (if v = off then 0 else column q v) =
      column q v - (if off = v then column q off else 0) := by
    by_cases h : v = off
    · simp [h]
    · simp [h, Ne.symm h]
  change (∑ v : I → Bool, if v = off then 0 else column q v) = _
  simp_rw [eq]
  rw [sum_sub_distrib, column_sum]
  simp [off, column, rate]

/-- **Joint inclusion of distinct labels in the raw history.** For a finite label set $S$, summing
table weights over tables whose envelope contains $S$ gives $(1-\prod_t(1-q_t))^{|S|}$. This
finite product identity holds even for arbitrary real parameters.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem joint {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (q : I → ℝ) (S : Finset E) :
    (∑ ω : E → I → Bool, if S ⊆ envelope ω then weight q ω else 0) = rate q ^ S.card := by
  classical
  let off : I → Bool := fun _ => false
  let f (e : E) (v : I → Bool) := if e ∈ S ∧ v = off then 0 else column q v
  calc
    _ = ∑ ω : E → I → Bool, ∏ e, f e (ω e) := by
      apply sum_congr rfl
      intro ω _
      by_cases h : S ⊆ envelope ω
      · rw [ite_eq_left h]
        apply prod_congr rfl
        intro e _
        have hh : ¬ (e ∈ S ∧ ω e = off) := fun hp => (mem_filter.mp (h hp.1)).2 hp.2
        simp [f,hh]
      · rw [ite_eq_right h]
        obtain ⟨e,he,hout⟩ := not_subset.mp h
        have hf : ω e = off := by simpa [envelope,off] using hout
        exact (prod_eq_zero (mem_univ e) (by simp [f,he,hf])).symm
    _ = ∏ e, ∑ v, f e v := (Fintype.prod_sum f).symm
    _ = ∏ e, if e ∈ S then rate q else 1 := by
      apply prod_congr rfl
      intro e _
      by_cases h : e ∈ S
      · simpa [f,h,off] using column_hit q
      · simp [f,h,column_sum]
    _ = _ := by simp

/-- **Normalization of the finite history law.** For finite label and round sets, the product
weights of all Boolean tables satisfy $\sum_\omega w(\omega)=1$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem total_weight {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (q : I → ℝ) : (∑ ω : E → I → Bool, weight q ω) = 1 := by
  simpa using joint q (∅ : Finset E)

private theorem miss_le_one {I : Type*} (S : Finset I) (q : I → ℝ)
    (h₀ : ∀ i, 0 ≤ q i) (h₁ : ∀ i, q i ≤ 1) : (∏ i ∈ S, (1 - q i)) ≤ 1 :=
  prod_le_one₀ (fun i _ => sub_nonneg.mpr (h₁ i)) (fun i _ => sub_le_self _ (h₀ i))

/-- **Nonnegativity of envelope inclusion.** If all finite round parameters lie in $[0,1]$, then
$1-\prod_t(1-q_t)\geq0$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem rate_nonneg {I : Type*} [Fintype I] (q : I → ℝ) (h₀ : ∀ i, 0 ≤ q i) (h₁ : ∀ i, q i ≤ 1) :
    0 ≤ rate q := sub_nonneg.mpr (miss_le_one univ q h₀ h₁)

/-- **Union bound for a single label.** For parameters $0\leq q_t\leq1$, the envelope inclusion
probability is at most $\sum_t q_t$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem rate_le_sum {I : Type*} [Fintype I] (q : I → ℝ) (h₀ : ∀ i, 0 ≤ q i) (h₁ : ∀ i, q i ≤ 1) :
    rate q ≤ ∑ t, q t := by
  classical
  suffices h : ∀ S : Finset I, 1 - (∏ t ∈ S, (1 - q t)) ≤ ∑ t ∈ S, q t from h univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert t S ht ih =>
    rw [prod_insert ht, sum_insert ht]
    have h := mul_le_of_le_one_right (h₀ t) (miss_le_one S q h₀ h₁)
    linarith

/-- **Available labels activated in one round.** At time $t<T$ take the labels of $H$ whose bit in
column $t$ is true; at times $t\geq T$ take the empty set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def activate {E : Type*} {T : ℕ} (H : Finset E) (ω : E → Fin T → Bool) (t : ℕ) :=
  if ht : t < T then H.filter fun e => ω e ⟨t,ht⟩ else ∅

private theorem activate_subset {E : Type*} [Fintype E] {T : ℕ} (H : Finset E)
    (ω : E → Fin T → Bool)
    (t : ℕ) : activate H ω t ⊆ envelope ω := by
  unfold activate
  split
  · rename_i ht
    intro e he
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro ho
    have h := (mem_filter.mp he).2
    have h' := congrFun ho ⟨t,ht⟩
    simp [h] at h'
  · exact empty_subset _

/-- **Evolution of the selected and available sets.** Initially the state is $(\varnothing,B)$. At
time $t$, activate the indicated bits of the available set, form the accepted set $N$, replace the
old selection $M$ by $M\cup N$, and use the live family after the dummy deletions $Z_t$ as the
next available set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def state {E V : Type*} [DecidableEq E] {T : ℕ} (s : E → Finset V)
    (C : Finset (Finset E)) (base : Finset E) (Z : ℕ → Finset E) (ω : E → Fin T → Bool) :
    ℕ → Finset E × Finset E
  | 0 => (∅,base)
  | t + 1 =>
    let prev := state s C base Z ω t
    let N := accepted s C prev.1 (activate prev.2 ω t)
    (prev.1 ∪ N, live s C prev.1 prev.2 N (Z t))

/-- **Accepted labels lie in the raw history.** For every Boolean table, finite initial catalogue,
dummy schedule and time $t$, the selected set at time $t$ lies in the union of all raw
activations.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem history_subset {E V : Type*} [Fintype E] [DecidableEq E] {T : ℕ} (s : E → Finset V)
    (C : Finset (Finset E)) (base : Finset E) (Z : ℕ → Finset E) (ω : E → Fin T → Bool) (t : ℕ) :
    (state s C base Z ω t).1 ⊆ envelope ω := by
  induction t with
  | zero => exact empty_subset _
  | succ t ih => exact union_subset ih ((accepted_subset ..).trans (activate_subset _ _ t))

end HistoricalEnvelope

/-- **Initial state of the random matching.** For every table and dummy schedule the initial state
is $(\varnothing,B)$, where $B$ is the entire starting catalogue.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc HistoricalEnvelope.state.eq_1

/-- **Successor state of the random matching.** At time $t+1$ the selection is $M_t\cup N_t$,
where $N_t$ consists of the accepted activations at time $t$. The new available family is the live
set computed using those acceptances and the dummy deletions $Z_t$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc HistoricalEnvelope.state.eq_2

attribute [inherit_doc HistoricalEnvelope.column] HistoricalEnvelope.column.eq_1
attribute [inherit_doc HistoricalEnvelope.envelope] HistoricalEnvelope.envelope.eq_1
attribute [inherit_doc HistoricalEnvelope.rate] HistoricalEnvelope.rate.eq_1
attribute [inherit_doc HistoricalEnvelope.activate] HistoricalEnvelope.activate.eq_1

end FourFiveColouring
