/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.StrengthenedComparisons
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tests on two states and a fair binary signal

The first signal reports which half of the unit interval was drawn. The second reports the
same bit in the low state and its opposite in the high state. Either signal alone leaves
any prior unchanged; together they identify the state. Thus martingale dominance can hold
without sufficiency, whereas the belief coarsening is sufficient. A threshold problem in
Lehmann's class separates the two states.
-/

open Domains.Economics.SignalStrengthening MathlibExt.Economics.StrengthenedComparisonsWanted

namespace DomainsTest.Economics.StrengthenedComparisons

private noncomputable def half : Bool → Set ℝ
  | false => Set.Icc 0 (1 / 2)
  | true => Set.Ioc (1 / 2) 1

private def piece (twist bit : Bool) : Set (Bool × ℝ) :=
  {p | p.2 ∈ half (bit.xor (twist && p.1))}

private theorem piece_distinct (twist : Bool) : piece twist false ≠ piece twist true := by
  intro h
  have hx : (false, (0 : ℝ)) ∈ piece twist false := by cases twist <;> norm_num [piece, half]
  rw [h] at hx
  cases twist <;> norm_num [piece, half] at hx

private noncomputable def report (twist : Bool) : Signal Bool where
  realizations := {piece twist false, piece twist true}
  nonempty := Finset.insert_nonempty _ _
  mem_subset := by
    intro s hs ⟨w, x⟩ hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> cases twist <;> cases w <;>
      simp [piece, half] at hx ⊢ <;> constructor <;> linarith
  mem_nonempty := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | h
    · exact ⟨(false, 0), by cases twist <;> norm_num [piece, half]⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨(false, 1), by cases twist <;> norm_num [piece, half]⟩
  mem_measurable := by
    intro s hs w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have hm (b : Bool) : MeasurableSet (half b) := by
      cases b
      · exact measurableSet_Icc
      · exact measurableSet_Ioc
    rcases hs with rfl | rfl
    · exact (hm (false.xor (twist && w))).nullMeasurableSet
    · exact (hm (true.xor (twist && w))).nullMeasurableSet
  pairwise_disjoint := by
    intro s hs t ht hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rw [Set.disjoint_left]
    rintro ⟨w, x⟩ hx hy
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> cases w <;> cases twist <;>
      simp_all [piece, half] <;> linarith
  covers := by
    ext ⟨w, x⟩
    simp only [Set.mem_iUnion₂, Finset.mem_insert, Finset.mem_singleton, Set.mem_prod,
      Set.mem_univ, true_and]
    cases w <;> cases twist <;> simp [piece, half] <;> grind

private theorem piece_mem (a b : Bool) : piece a b ∈ (report a).realizations := by
  cases b <;> simp [report]

private theorem half_volume (i : Bool) : MeasureTheory.volume.real (half i) = 1 / 2 := by
  cases i <;> norm_num [half]

private theorem halves_equal (a b w : Bool) : sectionProbability Bool (piece a b) w = 1 / 2 :=
  half_volume (b.xor (a && w))

private theorem posterior_fair (ν : Bool → ℝ) (hn : ∑ w, ν w = 1) (a : Bool)
    {s : Set (Bool × ℝ)} (hs : s ∈ (report a).realizations) : posterior Bool ν s = ν := by
  have hsec (w : Bool) : sectionProbability Bool s w = 1 / 2 := by
    rcases Finset.mem_insert.mp hs with rfl | h
    · exact halves_equal _ _ _
    · obtain rfl := Finset.mem_singleton.mp h
      exact halves_equal _ _ _
  funext w
  delta posterior eventProbability
  simp only [hsec, ← Finset.sum_mul, hn, one_mul]
  ring

private theorem slice_section (i j w : Bool) :
    sectionProbability Bool (piece false i ∩ piece true j) w =
      if w = (i != j) then 1 / 2 else 0 := by
  change MeasureTheory.volume.real (half (i.xor (false && w)) ∩ half (j.xor (true && w))) = _
  have hdis : Disjoint (half false) (half true) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂.1
  cases i <;> cases j <;> cases w <;> simp [Bool.xor, Set.disjoint_iff_inter_eq_empty.mp hdis,
    Set.disjoint_iff_inter_eq_empty.mp hdis.symm, half_volume]

private theorem slice_mass (ν : Bool → ℝ) (i j : Bool) :
    eventProbability Bool ν (piece false i ∩ piece true j) = (ν (i != j)) / 2 := by
  delta eventProbability
  simp [slice_section, mul_ite, div_eq_mul_inv]

private theorem fair_martingale : martingaleDominates Bool (report false) (report true) := by
  intro ν _ hn t ht hp
  obtain ⟨j, rfl⟩ : ∃ j, t = piece true j := by
    rcases Finset.mem_insert.mp ht with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, Finset.mem_singleton.mp h⟩
  have hmass : eventProbability Bool ν (piece true j) = 1 / 2 := by
    delta eventProbability
    simp only [halves_equal, ← Finset.sum_mul, hn, one_mul]
  have hreal : (report false).realizations = {piece false false, piece false true} := rfl
  rw [posterior_fair ν hn true ht, hreal,
    Finset.sum_insert (by simpa using piece_distinct false), Finset.sum_singleton,
    posterior_fair ν hn false (piece_mem _ false), posterior_fair ν hn false (piece_mem _ true),
    ← add_smul, hmass, slice_mass, slice_mass]
  have hsum : ν false + ν true = 1 := by simpa [Fintype.sum_bool, add_comm] using hn
  cases j <;> simp [hsum, add_comm (ν true) (ν false)]

private noncomputable def prior : Bool → ℝ := fun _ => 1 / 2

private theorem pos_prior : ∀ w, 0 < prior w := fun _ => by norm_num [prior]

private theorem sum_prior : ∑ w, prior w = 1 := by norm_num [prior, Fintype.sum_bool]

private theorem join_changes_experiment : ¬ blackwellEquivalent Bool prior
    (Signal.join Bool (report false) (report true)) (report false) := by
  classical
  let k := piece false false ∩ piece true false
  let b := posterior Bool prior k
  have hk : k ∈ (Signal.join Bool (report false) (report true)).realizations := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr
      ⟨piece_mem false false, piece_mem true false⟩, rfl⟩, (false, 0), ?_⟩
    norm_num [k, piece, half]
  have hprob : eventProbability Bool prior k = 1 / 4 := by norm_num [k, slice_mass, prior]
  have hb : b ≠ prior := by
    intro heq
    have hcoord := congrFun heq true
    dsimp only [b] at hcoord
    delta posterior at hcoord
    norm_num [hprob, k, slice_section, prior] at hcoord
  let atB (s : Set (Bool × ℝ)) :=
    (Finsupp.single (posterior Bool prior s) (eventProbability Bool prior s)) b
  have heval (p : Signal Bool) : (experiment Bool prior p) b = ∑ s ∈ p.realizations, atB s :=
    Finsupp.finsetSum_apply _ _ _
  have hold : (experiment Bool prior (report false)) b = 0 := by
    rw [heval]
    apply Finset.sum_eq_zero
    intro s hs
    simp [atB, posterior_fair prior sum_prior false hs, hb.symm]
  have hle : atB k ≤ (experiment Bool prior (Signal.join Bool (report false) (report true))) b := by
    rw [heval]
    refine Finset.single_le_sum (f := atB) (fun s _ => ?_) hk
    have hn : 0 ≤ eventProbability Bool prior s :=
      Finset.sum_nonneg fun w _ => mul_nonneg (pos_prior w).le MeasureTheory.measureReal_nonneg
    simp only [atB, Finsupp.single_apply]
    split_ifs <;> positivity
  intro heq
  rw [show experiment Bool prior _ = _ from heq, hold] at hle
  norm_num [atB, b, hprob] at hle

-- Part 1 detects the strict gain from observing both reports.
private theorem not_sufficient : ¬ sufficient Bool prior (report false) (report true) :=
  fun h => join_changes_experiment
    (((strengthenedComparisons_coincide Bool prior pos_prior sum_prior).1 _ _).mp h)

/-- **Two reports that distinguish martingale dominance from sufficiency.** On two states,
there are signals $p,q$ satisfying $p\,M\,q$ but not $p\,S\,q$ under the uniform prior. -/
public theorem exists_martingale_not_sufficient : ∃ p q : Signal Bool,
    martingaleDominates Bool p q ∧ ¬ sufficient Bool (fun _ => 1 / 2) p q :=
  ⟨report false, report true, fair_martingale, not_sufficient⟩

-- The original relations in part 2 differ even though their strengthenings agree.
example : martingaleDominates Bool (report false) (report true) ∧
    blackwellDominates Bool prior (report false) (report true) ∧
    ¬ strengthening Bool (blackwellDominates Bool prior) (report false) (report true) := by
  have chain := (strengthenedComparisons_coincide Bool prior pos_prior sum_prior).2.1
  exact ⟨fair_martingale, chain.2.2.2 _ _ fair_martingale,
    fun h => not_sufficient (chain.2.1 _ _ h)⟩

-- Part 3 applies to the natural order on the two states, including the pair false < true.
example : (∃ D ∈ lehmannClass Bool (· ≤ ·), ¬ ∃ a ∈ D.val,
    IsMaxOn (fun b => b false) D.val a ∧ IsMaxOn (fun b => b true) D.val a) ∧
    strengthening Bool (valueDominates Bool prior (lehmannClass Bool (· ≤ ·))) =
      revealOrRefine Bool prior := by
  have orders := (strengthenedComparisons_coincide Bool prior pos_prior sum_prior).2.2.1.2.2.2.2
  exact ⟨orders.1 _ inferInstance false true (by decide), orders.2 _ inferInstance⟩

-- Part 4 turns the positive martingale comparison into sufficiency only after pooling.
example : sufficient Bool prior (Signal.beliefCoarsening Bool prior (report false)) (report true) ∧
    ¬ sufficient Bool prior (report false) (report true) :=
  ⟨((strengthenedComparisons_coincide Bool prior pos_prior sum_prior).2.2.2 _ _).mp fair_martingale,
    not_sufficient⟩

end DomainsTest.Economics.StrengthenedComparisons
