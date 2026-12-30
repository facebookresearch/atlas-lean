/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Evaluation

/-!
# The equations and normalized bounds exclude positivity on triples
-/

namespace MathlibExt.NielsenLengths

example (D : Cost) (inv : Odd.Invariant D) (h : ∀ g, |D g| ≤ 16) (z : cost D [] = 0)
    (one : cost D [initial] = 1) (eq : Sequence.Equations D) :
    ¬ Form (triples (Alignments.family D)) :=
  Evaluator.incompatible D inv h z one eq

end MathlibExt.NielsenLengths
