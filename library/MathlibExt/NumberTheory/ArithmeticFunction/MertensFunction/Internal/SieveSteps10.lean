/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 10 (internal)

The runs of `check` from `1572863` to `1835007`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_1835007 : check 32 1572863 (-12) 1835007 236 = true := by decide +kernel

/-- Stage 10 of the certificate: `Certified` from `1572863` to `1835007`. -/
public lemma stage10 (h : Certified 1572863 (-12)) : Certified 1835007 236 := by
  have h : Certified 1835007 236 := checked run_1835007 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
