/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Solomonoff.Cylinders

/-!
# Infinite continuations of monotone output

The events that a given prefix is followed by at least `n` more letters decrease with `n`.
Their intersection keeps precisely the streams with unbounded output after this prefix.
Universality provides a positive cylinder of such streams for every prefix.
-/

@[expose] public section

namespace Cslib.Solomonoff

open MeasureTheory Set Filter Topology

variable {X : Type} [Primcodable X] (U : Machine X)

/-- The output begins with `x` and includes at least `n` further letters. -/
def tailEvent (x : List X) (n : ℕ) : Set (ℕ → Bool) :=
  ⋃ y : Fin n → X, event U (x ++ List.ofFn y)

/-- The unnormalized measure mixture is the probability of infinite output beginning with
`x`, with infinite output specified by extensions of every finite length. -/
noncomputable def mixture (x : List X) : ℝ :=
  (fair (⋂ n : ℕ, tailEvent U x n)).toReal

private theorem tail_antitone (x : List X) : Antitone (tailEvent U x) := by
  refine antitone_nat_of_succ_le fun n => iUnion_subset fun y => ?_
  rw [List.ofFn_succ', List.concat_eq_append, ← List.append_assoc]
  exact (event_anti U (List.prefix_append _ _)).trans
    (subset_iUnion (fun z : Fin n → X => event U (x ++ List.ofFn z)) (fun i => y i.castSucc))

/-- For a finite numbered output alphabet the probabilities of length-`n` extensions
of `x` sum to a sequence tending to its mixture probability. -/
theorem tendsto_prior_sum [Fintype X] (x : List X) :
    Tendsto (fun n : ℕ => ∑ y : Fin n → X, prior U (x ++ List.ofFn y))
      atTop (𝓝 (mixture U x)) := by
  have hm (n : ℕ) : MeasurableSet (tailEvent U x n) :=
    MeasurableSet.iUnion (fun _ => measurableSet_event U _)
  have h := tendsto_measure_iInter_atTop (μ := fair) (fun i => (hm i).nullMeasurableSet)
    (tail_antitone U x) ⟨0, measure_ne_top _ _⟩
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h).congr'
    (Eventually.of_forall fun n => ?_)
  exact (prior_sum U (fun y : Fin n → X => x ++ List.ofFn y)
    (fun _ _ e => List.ofFn_injective (List.append_cancel_left e)) (by simp)).symm

/-- Infinite continuation requires the given prefix, so `measureReal_mono` bounds its
probability by the prior of that prefix. -/
theorem mixture_le_prior (x : List X) : mixture U x ≤ prior U x := by
  apply measureReal_mono (μ := fair)
  exact (iInter_subset (tailEvent U x) 0).trans
    (iUnion_subset fun y => event_anti U (List.prefix_append _ _))

private def printer (x : List X) (a : X) : Machine X where
  initial := 0
  cmd n := (false, some (x[n]?.getD a), n + 1, 0)
  effective := by
    have letter := (Primrec.list_getElem?.to_comp.comp (.const x)
      Computable.id).option_getD (.const a)
    exact (Computable.const false).pair ((Computable.option_some_iff.mpr letter).pair
      (Computable.succ.pair (.const 0)))

private theorem printer_run (x : List X) (a : X) (n : ℕ) :
    (tick (printer x a))^[n] (0, [], []) =
      (n, [], x.take n ++ List.replicate (n - x.length) a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hn : n < x.length
    · rw [List.take_succ_eq_append_getElem hn, Nat.sub_eq_zero_of_le hn.le,
        Nat.sub_eq_zero_of_le hn]
      simp [tick, printer, List.getElem?_eq_getElem hn]
    · have hl := le_of_not_gt hn
      rw [Nat.succ_sub hl, List.replicate_succ']
      simp [tick, printer, List.take_of_length_le hl, List.take_of_length_le (hl.trans n.le_succ),
        List.getElem?_eq_none hl]

/-- For a universal machine on a nonempty numbered alphabet each prefix has strictly
positive mixture probability. One header prints the word and then repeats a letter forever. -/
theorem mixture_pos [Nonempty X] (hu : Universal U) (x : List X) : 0 < mixture U x := by
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨q, hq⟩ := hu (printer x a)
  have h : cyl q ⊆ ⋂ n : ℕ, tailEvent U x n := by
    refine subset_iInter fun n => ?_
    have hp : writes U q (x ++ List.ofFn (fun _ : Fin n => a)) := by
      rw [← List.append_nil q, hq, List.ofFn_const]
      refine ⟨x.length + n, ?_⟩
      unfold out
      rw [show (printer x a).initial = 0 from rfl, printer_run,
        List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact (subset_iUnion (fun r : {r // writes U r _} => cyl r.val) ⟨q, hp⟩).trans
      (subset_iUnion (fun y : Fin n → X => event U (x ++ List.ofFn y)) (fun _ => a))
  exact lt_of_lt_of_le (by rw [fair_cyl]; positivity) (measureReal_mono (μ := fair) h)

end Cslib.Solomonoff
