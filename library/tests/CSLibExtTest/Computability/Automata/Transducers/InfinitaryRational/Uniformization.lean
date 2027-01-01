/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Transducers.InfinitaryRational.Uniformization

/-!
# Classes of functions on infinite words: separating and boundary examples

* Whatever a machine that computes `f` has written is a prefix of the value.
* Dropping the first letter is sequential but not letter-to-letter sequential.
* Deciding whether infinitely many letters are `true` is not continuous, hence neither computable
  nor sequential.
* With one output letter, every relation has a letter-to-letter sequential uniformizer.
-/

namespace CSLibExtTest.Computability.Automata.Transducers.InfinitaryRational.Uniformization

open Cslib Cslib.Automata

-- A machine that computes `f` never writes anything but prefixes of the value.
example {State Work A B : Type*} {M : TypeTwoMachine State Work A B} {d : Set (ωSequence A)}
    {f : d → ωSequence B} (h : M.Computes f) (x : d) (n : ℕ) :
    (M.run x n).output = (f x).take (M.run x n).output.length := by
  obtain ⟨m, hm⟩ := (h x).2 (M.run x n).output.length
  have hn := M.output_run_prefix x.val (le_max_left n m)
  have hm' := hm.trans (M.output_run_prefix x.val (le_max_right n m))
  exact (List.prefix_of_prefix_length_le hn hm' (by simp)).eq_of_length (by simp)

/-- Drop the first letter. -/
private def dropFirst : ↥(Set.univ : Set (ωSequence Bool)) → ωSequence Bool := fun x => x.val.tail

-- A transducer that writes nothing on the first letter computes it.
example : IsOmegaSequential dropFirst := by
  let S : SequentialTransducer Bool Bool Bool :=
    ⟨fun q a => (true, if q then [a] else []), false, Set.univ, [], fun _ => []⟩
  refine ⟨Bool, inferInstance, S, fun x => ?_⟩
  have hstate : ∀ n, S.runState S.start (x.val.take (n + 1)) = true := by
    intro n
    rw [ωSequence.take_succ', SequentialTransducer.runState_append]
    rfl
  have hblocks : ∀ n, ((S.omegaBlocks x).take (n + 2)).flatten = (dropFirst x).take n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ωSequence.take_succ', List.flatten_append, ih, ωSequence.take_succ']
      change _ ++ [if S.runState S.start (x.val.take (n + 1)) then [x.val (n + 1)] else []].flatten
        = _
      rw [hstate]
      rfl
  refine ⟨fun n => ?_, fun k => ⟨k + 2, by simp [hblocks]⟩⟩
  rcases n with _ | _ | n
  · rfl
  · rfl
  · simp [hblocks]

-- It is not letter-to-letter sequential: its first letter does not depend on the first input letter.
example : ¬ IsOmegaLetterToLetter dropFirst := by
  rintro ⟨State, _, M, hM⟩
  have h1 := hM ⟨ωSequence.const true, trivial⟩ 0
  have h2 := hM ⟨ωSequence.cons true (ωSequence.const false), trivial⟩ 0
  exact absurd (h1.trans h2.symm) (by decide)

/-- Say on every output position whether the input has infinitely many letters `true`. -/
private noncomputable def often : ↥(Set.univ : Set (ωSequence Bool)) → ωSequence Bool := by
  classical
  exact fun x => ωSequence.const (decide (∀ n, ∃ m ≥ n, x.val m = true))

private theorem often_not_continuous : ¬ Continuous often := by
  classical
  intro h
  obtain ⟨k, hk⟩ := (ωSequence.continuousAt_subtype_iff_prefix often
    ⟨ωSequence.const true, trivial⟩).mp h.continuousAt 1
  have hnear := hk ⟨⟨fun n => decide (n < k)⟩, trivial⟩ (by
    rw [ωSequence.cylinder_def]
    intro n hn
    exact decide_eq_true hn)
  rw [ωSequence.cylinder_def] at hnear
  have h0 := hnear 0 Nat.zero_lt_one
  have hyes : often ⟨ωSequence.const true, trivial⟩ 0 = true :=
    decide_eq_true fun n => ⟨n, le_rfl, rfl⟩
  have hno : often ⟨⟨fun n => decide (n < k)⟩, trivial⟩ 0 = false := by
    refine decide_eq_false fun h => ?_
    obtain ⟨m, hm, hlt⟩ := h k
    exact absurd (of_decide_eq_true hlt : m < k) (by omega)
  rw [hyes, hno] at h0
  cases h0

example : ¬ IsOmegaComputable often := fun h => often_not_continuous h.continuous

example : ¬ IsOmegaSequential often := fun h => often_not_continuous h.continuous

-- With one output letter there is only one infinite output word, so every relation is uniformizable.
example {A : Type*} (r : ωSequence A → ωSequence Unit → Prop) :
    UniformizableIn (fun _ f => IsOmegaLetterToLetter f) r := by
  refine ⟨{x | ∃ y, r x y}, fun _ => ωSequence.const (), ⟨rfl, ?_⟩, Unit, inferInstance,
    ⟨fun _ _ => ((), ()), ()⟩, fun _ _ => rfl⟩
  rintro ⟨x, y, hy⟩
  exact (show ωSequence.const () = y from ωSequence.ext fun _ => rfl) ▸ hy

end CSLibExtTest.Computability.Automata.Transducers.InfinitaryRational.Uniformization
