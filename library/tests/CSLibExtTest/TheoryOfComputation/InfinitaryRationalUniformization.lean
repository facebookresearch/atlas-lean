/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.InfinitaryRationalUniformization

/-!
# Undecidability of uniformization: instances and the need for two output letters

* No machine decides from the code of an arbitrary Büchi transducer whether its relation has a
  computable uniformizer.
* This holds already over the binary alphabet, and also if the property asks for a total domain.
* The numbered table keeps the letters of both tapes.
* With a single output letter every relation is uniformizable, so the hypothesis of two output
  letters in the theorem for fixed alphabets is needed.
-/

namespace CSLibExtTest.TheoryOfComputation.InfinitaryRationalUniformization

open Cslib Cslib.Automata Cslib.Automata.BuchiTransducer Cslib.Decidability

-- The alphabets are part of the input, and the property is asked of every transducer.
example (D : ℕ × ℕ × BuchiTransducer ℕ ℕ → Prop)
    (hD : ∀ (m k : ℕ) (t : BuchiTransducer (Fin m) (Fin k)),
      D (m, k, t.numbered) ↔ UniformizableIn (fun _ f => IsOmegaComputable f) t.Realizes) :
    ¬ TM2Decidable D :=
  not_tm2Decidable_uniformizable.1 D fun m k t _ => hD m k t

-- The same with a total domain as part of the property.
example (D : ℕ × ℕ × BuchiTransducer ℕ ℕ → Prop)
    (hD : ∀ (m k : ℕ) (t : BuchiTransducer (Fin m) (Fin k)), D (m, k, t.numbered) ↔
      t.domain = Set.univ ∧ UniformizableIn (fun _ f => IsOmegaSequential f) t.Realizes) :
    ¬ TM2Decidable D :=
  not_tm2Decidable_uniformizable.2.2.1 D fun m k t ht =>
    (hD m k t).trans ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

-- A fixed binary alphabet on both tapes.
example : ¬ TM2Decidable (fun t : BuchiTransducer Bool Bool =>
    UniformizableIn (fun _ f => IsOmegaComputable f) t.Realizes) :=
  not_tm2Decidable_of_iff_uniformizableIn (fun _ _ hf => hf.isOmegaComputable)
    (fun _ _ hf => hf.continuous) fun _ _ => Iff.rfl

-- Different fixed alphabets, the output alphabet infinite.
example : ¬ TM2Decidable (fun t : BuchiTransducer (Fin 3) ℕ =>
    UniformizableIn (fun _ f => IsOmegaLetterToLetter f) t.Realizes) :=
  not_tm2Decidable_of_iff_uniformizableIn (fun _ _ hf => hf)
    (fun _ _ hf => hf.isOmegaSequential.continuous) fun _ _ => Iff.rfl

example : numbered (m := 2) (k := 3) ⟨0, [1], [(0, ([1, 0], [2]), 1), (1, ([], [0]), 0)]⟩ =
    ⟨0, [1], [(0, ([1, 0], [2]), 1), (1, ([], [0]), 0)]⟩ := rfl

-- With one output letter the constant property `True` is the right answer, and it is decidable.
example (t : BuchiTransducer Bool Unit) :
    True ↔ UniformizableIn (fun _ f => IsOmegaComputable f) t.Realizes := by
  refine ⟨fun _ => ⟨t.domain, fun _ => ωSequence.const (), ⟨rfl, ?_⟩,
    IsOmegaLetterToLetter.isOmegaComputable
      ⟨Unit, inferInstance, ⟨fun _ _ => ((), ()), ()⟩, fun _ _ => rfl⟩⟩, fun _ => trivial⟩
  rintro ⟨x, y, hy⟩
  exact (show ωSequence.const () = y from ωSequence.ext fun _ => rfl) ▸ hy

example : TM2Decidable (fun _ : BuchiTransducer Bool Unit => True) :=
  tm2Decidable_iff_computablePred.mpr
    (ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, by simp⟩)

end CSLibExtTest.TheoryOfComputation.InfinitaryRationalUniformization
