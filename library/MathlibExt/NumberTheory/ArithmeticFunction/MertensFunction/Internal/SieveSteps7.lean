/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 7 (internal)

The runs of `check` from `778532` to `1048575`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_1048575 : check 33 778532 23 1048575 257 = true := by decide +kernel

/-- Stage 7 of the certificate: `Certified` from `778532` to `1048575`. -/
public lemma stage7 (h : Certified 778532 23) : Certified 1048575 257 := by
  have h : Certified 1048575 257 := checked run_1048575 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
