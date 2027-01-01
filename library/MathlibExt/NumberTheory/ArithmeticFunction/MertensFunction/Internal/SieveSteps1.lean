/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.Internal.SieveCore

/-!
# Kernel runs of the sieve certificate, stage 1 (internal)

The runs of `check` from `0` to `32767`, each checked by `decide +kernel` in its own
declaration.
-/

namespace MetaMathlibExt.MertensSieve.Internal

private lemma run_684 : check 10 0 0 684 (-12) = true := by decide +kernel

private lemma run_1023 : check 100 684 (-12) 1023 (-4) = true := by decide +kernel

private lemma run_2047 : check 100 1023 (-4) 2047 7 = true := by decide +kernel

private lemma run_4095 : check 100 2047 7 4095 (-19) = true := by decide +kernel

private lemma run_8191 : check 100 4095 (-19) 8191 22 = true := by decide +kernel

private lemma run_16383 : check 120 8191 22 16383 (-32) = true := by decide +kernel

private lemma run_32767 : check 90 16383 (-32) 32767 26 = true := by decide +kernel

/-- Stage 1 of the certificate: `Certified` from `0` to `32767`. -/
public lemma stage1 (h : Certified 0 0) : Certified 32767 26 := by
  have h : Certified 684 (-12) := checked run_684 h
  have h : Certified 1023 (-4) := checked run_1023 h
  have h : Certified 2047 7 := checked run_2047 h
  have h : Certified 4095 (-19) := checked run_4095 h
  have h : Certified 8191 22 := checked run_8191 h
  have h : Certified 16383 (-32) := checked run_16383 h
  have h : Certified 32767 26 := checked run_32767 h
  exact h

end MetaMathlibExt.MertensSieve.Internal
