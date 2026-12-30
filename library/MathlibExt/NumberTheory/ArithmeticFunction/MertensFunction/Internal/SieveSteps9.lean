/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 9 (internal)

The runs of `check` from `1310719` to `1572863`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_1572863 : check 32 1310719 (-96) 1572863 (-12) = true := by decide +kernel

/-- Stage 9 of the certificate: `Certified` from `1310719` to `1572863`. -/
public lemma stage9 (h : Certified 1310719 (-96)) : Certified 1572863 (-12) := by
  have h : Certified 1572863 (-12) := checked run_1572863 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
