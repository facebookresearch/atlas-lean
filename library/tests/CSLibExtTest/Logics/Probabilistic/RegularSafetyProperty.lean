/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.RegularSafetyProperty
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for regular safety properties

On the Markov decision process with one state and one action, the point mass at its only infinite
path is a path law. For the error automaton whose bad prefixes are the nonempty words, read through
the identity projection, `regular_safety_property` gives the words without a bad prefix; the
projected trace of every path begins with the bad prefix `[()]`, so every adversary gives
probability zero and no state satisfies the probabilistic safety property.
-/

namespace CSLibExtTest.Logics.Probabilistic.RegularSafetyProperty

open MeasureTheory Cslib.Probabilistic
open MarkovDecisionProcessWanted RegularSafetyPropertyWanted

/-- The Markov decision process with one state and one action, which loops. -/
private noncomputable def loop : MDP Unit Unit Unit where
  initial := ()
  transition := fun _ _ => some (PMF.pure ())
  label := fun _ => ∅
  no_deadlocks := fun _ => ⟨(), _, rfl⟩

/-- Every transition of `loop` has weight one. -/
private theorem weight_loop (s a t : Unit) : weight loop s a t = 1 := by
  rw [weight_of_transition_eq_some (p := PMF.pure ()) rfl]
  exact PMF.pure_apply_self ()

/-- The only infinite path of `loop`. -/
private noncomputable def path : InfinitePath loop () where
  states := fun _ => ()
  actions := fun _ => ()
  starts := rfl
  step_enabled := fun _ => ⟨_, rfl⟩
  step_pos := fun _ => by simp [weight_loop]

/-- Every history of `loop` defines a cylinder that contains `path`. -/
private theorem path_mem_cylinder (ρ : History loop) : path ∈ cylinder () ρ := by
  change path.trace ρ.length = ρ.val
  refine Prod.ext rfl (List.ext_get ?_ fun _ _ _ => Subsingleton.elim _ _)
  simp [InfinitePath.trace, History.length]

/-- Every history of `loop` has probability one under every adversary. -/
private theorem probability_eq_one (σ : Adversary loop) (ρ : History loop) :
    ρ.probability σ = 1 := by
  rw [History.probability_eq_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  have h : ∀ q : PMF Unit, q () = 1 := fun q => by simpa using q.tsum_coe
  rw [weight_loop, h, one_mul]

/-- The adversary of `loop` that always takes its only action. -/
private noncomputable def always : Adversary loop where
  actionLaw := fun _ => PMF.pure ()
  admissible := fun _ _ _ => ⟨_, rfl⟩

/-- The point mass at `path`, for every adversary. -/
private noncomputable def μ : Adversary loop → ∀ s : Unit, Measure (InfinitePath loop s) :=
  fun _ _ => Measure.dirac path

/-- The regular safety data of an error automaton on `loop`, read through the identity projection,
for the path law `μ`. -/
private noncomputable def Φ {Q : Type} [Fintype Q] (err : DFA Unit Q) :=
  regular_safety_property Unit err loop id Function.injective_id some
    (fun _ _ => Option.some_inj.trans eq_comm)
    (fun a => ⟨fun h => absurd h (Option.some_ne_none a), fun h => absurd rfl (h a)⟩)
    μ (fun _ _ => Measure.dirac.isProbabilityMeasure)
    (fun σ _ ρ _ => by
      rw [show μ σ () = Measure.dirac path from rfl,
        Measure.dirac_apply_of_mem (path_mem_cylinder ρ), probability_eq_one])

/-- The error automaton over a one-letter alphabet whose bad prefixes are the nonempty words. -/
private def nonemptyErr : DFA Unit Bool where
  step := fun _ _ => true
  start := false
  accept := {true}

private theorem nil_not_mem : [] ∉ nonemptyErr.accepts := by
  simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom, nonemptyErr]

private theorem evalFrom_true (l : List Unit) : nonemptyErr.evalFrom true l = true := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

private theorem cons_mem (a : Unit) (l : List Unit) : a :: l ∈ nonemptyErr.accepts := by
  rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons]
  exact evalFrom_true l

-- The projected trace of length two of `path` is `[(), ()]`.
example : List.filterMap some (wordPrefix path.actions 2) = [(), ()] := by
  rw [wordPrefix_eq]
  rfl

-- Only the empty word has no bad prefix.
example : (Φ nonemptyErr).1.langFin = {[]} := by
  rw [(Φ nonemptyErr).2.2.1]
  ext w
  cases w with
  | nil =>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true, List.prefix_nil]
    rintro u rfl
    exact nil_not_mem
  | cons a l =>
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, reduceCtorEq, iff_false, not_forall]
    exact ⟨[a], List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩, fun h => h (cons_mem a [])⟩

-- No infinite word avoids the bad prefixes: its prefix of length one is bad.
example : (Φ nonemptyErr).1.langInf = ∅ := by
  rw [(Φ nonemptyErr).2.1]
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
  exact ⟨1, by simpa [wordPrefix_eq] using cons_mem (w 0) []⟩

/-- No path of `loop` is safe for `nonemptyErr`: its projected trace begins with `[()]`. -/
private theorem safePaths_eq_empty : safePaths loop () nonemptyErr some = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  rw [mem_safePaths_iff] at hx
  exact hx 1 [()] (by simp [wordPrefix_eq]) (cons_mem () [])

-- Every adversary gives probability zero, so no state satisfies the probabilistic safety
-- property, whatever its bound.
example (σ : Adversary loop) : (Φ nonemptyErr).1.prob σ () = 0 := by
  rw [(Φ nonemptyErr).2.2.2.1]
  simp only [safePaths_eq_empty, measure_empty]

example (p : ENNReal) : ¬ (Φ nonemptyErr).1.sat () p := by
  intro h
  rw [(Φ nonemptyErr).2.2.2.2.1] at h
  obtain ⟨hp, -, hle⟩ := h
  have h0 : (Φ nonemptyErr).1.prob always () = 0 := by
    rw [(Φ nonemptyErr).2.2.2.1]
    simp only [safePaths_eq_empty, measure_empty]
  exact absurd (h0 ▸ hle always) (not_le.mpr hp)

end CSLibExtTest.Logics.Probabilistic.RegularSafetyProperty
