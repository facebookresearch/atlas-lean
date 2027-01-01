/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 8 (internal)

The runs of `check` from `1048575` to `1310719`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_1310719 : check 32 1048575 257 1310719 (-96) = true := by decide +kernel

/-- Stage 8 of the certificate: `Certified` from `1048575` to `1310719`. -/
public lemma stage8 (h : Certified 1048575 257) : Certified 1310719 (-96) := by
  have h : Certified 1310719 (-96) := checked run_1310719 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
