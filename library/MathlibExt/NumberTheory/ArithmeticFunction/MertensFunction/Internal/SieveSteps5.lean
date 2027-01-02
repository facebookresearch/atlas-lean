/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 5 (internal)

The runs of `check` from `371178` to `524287`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_524287 : check 28 371178 (-36) 524287 (-125) = true := by decide +kernel

/-- Stage 5 of the certificate: `Certified` from `371178` to `524287`. -/
public lemma stage5 (h : Certified 371178 (-36)) : Certified 524287 (-125) := by
  have h : Certified 524287 (-125) := checked run_524287 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
