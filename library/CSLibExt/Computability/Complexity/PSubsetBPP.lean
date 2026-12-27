/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PairProjection
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Deterministic polynomial time and bounded error

Every decision problem in `P` belongs to `BPP`: ignore the random tape by setting the random-bit
bound to the zero polynomial and running the deterministic polynomial-time decider on the first
projection of the input pair. On every input, the single empty random string accepts with
probability `1` on yes-instances (at least `2/3`) and `0` on no-instances (at most `1/3`).

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
  (web draft of 8 January 2007, §7.1, Definition 7.4 and the paragraph following
  Remark 7.3)][arora2007complexity] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Complexity.Classes

/-- **Inclusion of P in BPP.** If a deterministic algorithm decides a binary language in
polynomial time, then a polynomial-time algorithm with uniformly random bits can decide it
with error probability at most $1/3$ on each input.

Proof note: using zero random bits (`p = 0`) and composing the deterministic decider with the
canonical polynomial-time first projection `Cslib.Complexity.isPolyTime_fst`, the single empty
random string satisfies the `BPP` acceptance bounds directly. This proof is derived here for the
repository's verifier-style definition of `BPP`.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(web draft of 8 January 2007, §7.1, Definition 7.4 and the paragraph following
Remark 7.3)][arora2007complexity] (not read; unverified). -/
public theorem p_subset_bpp : MetaMathlibExt.ComplexityTheory.P ⊆ BPP := by
  rintro L hL
  refine ⟨0, L ∘ Prod.fst, Cslib.Complexity.isPolyTime_fst.comp hL, fun x => ?_⟩
  simp only [Polynomial.eval_zero, Function.comp_apply, pow_zero]
  constructor <;> intro hx <;> simp [hx]

end Cslib.Complexity.Classes
