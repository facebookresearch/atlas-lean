/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 11 (internal)

The runs of `check` from `1835007` to `2097151`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_2097151 : check 32 1835007 236 2097151 (-362) = true := by decide +kernel

/-- Stage 11 of the certificate: `Certified` from `1835007` to `2097151`. -/
public lemma stage11 (h : Certified 1835007 236) : Certified 2097151 (-362) := by
  have h : Certified 2097151 (-362) := checked run_2097151 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
