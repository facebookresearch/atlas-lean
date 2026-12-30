/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 2 (internal)

The runs of `check` from `32767` to `131071`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_65535 : check 90 32767 26 65535 14 = true := by decide +kernel

private lemma run_131071 : check 60 65535 14 131071 (-20) = true := by decide +kernel

/-- Stage 2 of the certificate: `Certified` from `32767` to `131071`. -/
public lemma stage2 (h : Certified 32767 26) : Certified 131071 (-20) := by
  have h : Certified 65535 14 := checked run_65535 h
  have h : Certified 131071 (-20) := checked run_131071 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
