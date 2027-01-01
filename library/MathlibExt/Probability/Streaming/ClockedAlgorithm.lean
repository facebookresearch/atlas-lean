/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.Algorithm
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Streaming algorithms with a clock or with fresh randomness

This file defines two variants of the model `StreamingAlgorithm`. In both, the memory has `2 ^ s`
possible contents, and the transition may use the position of the current element, that is, the
number of elements already read. This clock costs no memory, and the output is computed without it.

- A `ClockedAlgorithm` has one random seed, free of charge and readable at every step, as a
  `StreamingAlgorithm` does. A `StreamingAlgorithm` becomes one by ignoring the position.
- A `FreshCoinAlgorithm` has no seed. Its initial state, each of its transitions and its output use
  a new random value from a finite nonempty set `C`, and all these values are independent and
  uniform. To use one of them again, the algorithm must have stored it in its memory.

## Main definitions

- `ClockedAlgorithm α R s`, `ClockedAlgorithm.output` and `ClockedAlgorithm.failProb`: algorithms
  with a clock, their output and their failure probability.
- `ClockedAlgorithm.ofStreaming`: a `StreamingAlgorithm` as an algorithm with an unused clock.
- `FreshCoinAlgorithm α C s` and `FreshCoinAlgorithm.failProb`: algorithms with fresh randomness
  and their failure probability.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace MathlibExt.Probability.Streaming

/-- **Streaming algorithm with a clock and `s` bits of memory.** A one-pass algorithm over the
alphabet `α` with `2 ^ s` possible memory contents. Its initial state, its transition and its real
output may depend on a random seed in `R`, as in a `StreamingAlgorithm`. The transition may also
depend on the position of the current element, that is, on the number of elements already read.
Neither the seed nor this clock is counted in the memory. The output depends only on the seed and
the final memory content. -/
structure ClockedAlgorithm (α R : Type*) (s : ℕ) where
  /-- What the memory holds before the first element, for each seed. -/
  init : R → Fin (2 ^ s)
  /-- What the memory holds after an element, for each seed, position, previous content and
  element. -/
  step : R → ℕ → Fin (2 ^ s) → α → Fin (2 ^ s)
  /-- The output, for each seed and final content. -/
  out : R → Fin (2 ^ s) → ℝ

namespace ClockedAlgorithm

variable {α R : Type*} {s : ℕ}

/-- **Output of a streaming algorithm with a clock.** What `A` outputs on the stream `l` when its
seed is `r`. The elements of `l` are read from left to right, the first one at position `0`. -/
def output (A : ClockedAlgorithm α R s) (r : R) (l : List α) : ℝ :=
  A.out r (l.foldlIdx (A.step r) (A.init r))

open Classical in
/-- **Failure probability of a streaming algorithm with a clock.** For a correctness predicate
`ok l y` ("output `y` is acceptable on the stream `l`"), the probability that the output of `A` on
`l` is not acceptable when the seed is uniform on the finite nonempty set `R`: the number of seeds
with an unacceptable output, divided by the number of all seeds. For an empty `R`, which is
excluded, this would be `0 / 0 = 0`. -/
@[nolint unusedArguments]
noncomputable def failProb [Fintype R] [Nonempty R] (A : ClockedAlgorithm α R s)
    (ok : List α → ℝ → Prop) (l : List α) : ℝ :=
  ((univ.filter fun r => ¬ ok l (A.output r l)).card : ℝ) / Fintype.card R

/-- **A streaming algorithm with an unused clock.** The `StreamingAlgorithm` `A`, regarded as a
`ClockedAlgorithm` whose transition ignores the position. -/
def ofStreaming (A : StreamingAlgorithm α R s) : ClockedAlgorithm α R s where
  init := A.init
  step r _ := A.step r
  out := A.out

end ClockedAlgorithm

/-- **Streaming algorithm with fresh randomness and `s` bits of memory.** A one-pass algorithm over
the alphabet `α` with `2 ^ s` possible memory contents and no seed. Its initial state depends on a
random value from `C`, each transition on a new one, and the real output on another new one. The
transition may also depend on the position of the current element, that is, on the number of
elements already read. This clock is not counted in the memory. Random values used earlier are
available later only through the memory content. -/
structure FreshCoinAlgorithm (α C : Type*) (s : ℕ) where
  /-- What the memory holds before the first element, for each random value. -/
  init : C → Fin (2 ^ s)
  /-- What the memory holds after an element, for each position, previous content, element and new
  random value. -/
  step : ℕ → Fin (2 ^ s) → α → C → Fin (2 ^ s)
  /-- The output, for each final content and new random value. -/
  out : Fin (2 ^ s) → C → ℝ

namespace FreshCoinAlgorithm

variable {α C : Type*} {s : ℕ}

open Classical in
/-- **Failure probability of a streaming algorithm with fresh randomness.** For a correctness
predicate `ok l y` ("output `y` is acceptable on the stream `l`"), the probability that the output
of `A` on `l` is not acceptable when the random values used for the initial state, at each element
of `l` and for the output are independent and uniform on the finite nonempty set `C`. The
definition averages over them one at a time, in the order in which `A` uses them. For an empty `C`,
which is excluded, the averages would be `0`. -/
@[nolint unusedArguments]
noncomputable def failProb [Fintype C] [Nonempty C] (A : FreshCoinAlgorithm α C s)
    (ok : List α → ℝ → Prop) (l : List α) : ℝ :=
  -- `next q` is the failure probability when `q` is the memory content after reading `a`.
  𝔼 c, l.foldrIdx (fun i a next q => 𝔼 c, next (A.step i q a c))
    (fun q => 𝔼 c, if ok l (A.out q c) then 0 else 1) 0 (A.init c)

end FreshCoinAlgorithm

end MathlibExt.Probability.Streaming
