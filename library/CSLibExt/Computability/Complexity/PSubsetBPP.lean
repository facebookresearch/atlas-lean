/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PairProjection

/-!
# P is contained in BPP

`p_subset_bpp`: a deterministic polynomial-time decider is a bounded-error randomized one that
uses no random bits. With zero coin flips there is exactly one coin string, and the verifier that
ignores it and runs the decider accepts it on every yes-instance and on no no-instance.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§7.1,
  Definition 7.4)][arora2007complexity]
-/

public section

namespace Cslib.Complexity.Classes

set_option autoImplicit false

/-- **Inclusion of P in BPP.** If a deterministic algorithm decides a binary language in
polynomial time, then a polynomial-time algorithm with uniformly random bits can decide it
with error probability at most $1/3$ on each input.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(web draft of 8 January 2007, §7.1, Definition 7.4 and the paragraph following
Remark 7.3)][arora2007complexity] (not read; unverified). -/
public theorem p_subset_bpp : MetaMathlibExt.ComplexityTheory.P ⊆ BPP := by
  intro L hL
  refine ⟨0, L ∘ Prod.fst, Cslib.Complexity.isPolyTime_fst.comp hL, fun x => ?_⟩
  simp only [Polynomial.eval_zero, pow_zero, Function.comp_apply]
  cases h : L x <;> simp

end Cslib.Complexity.Classes
