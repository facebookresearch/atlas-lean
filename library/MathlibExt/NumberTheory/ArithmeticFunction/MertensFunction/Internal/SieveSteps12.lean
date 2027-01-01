/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 12 (internal)

The runs of `check` from `2097151` to `2160534`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_2160534 : check 8 2097151 (-362) 2160534 (-498) = true := by decide +kernel

/-- Stage 12 of the certificate: `Certified` from `2097151` to `2160534`. -/
public lemma stage12 (h : Certified 2097151 (-362)) : Certified 2160534 (-498) := by
  have h : Certified 2160534 (-498) := checked run_2160534 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
