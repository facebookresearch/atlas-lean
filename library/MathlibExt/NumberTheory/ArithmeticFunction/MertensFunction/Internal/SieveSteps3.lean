/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 3 (internal)

The runs of `check` from `131071` to `262143`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_262143 : check 60 131071 (-20) 262143 24 = true := by decide +kernel

/-- Stage 3 of the certificate: `Certified` from `131071` to `262143`. -/
public lemma stage3 (h : Certified 131071 (-20)) : Certified 262143 24 := by
  have h : Certified 262143 24 := checked run_262143 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
