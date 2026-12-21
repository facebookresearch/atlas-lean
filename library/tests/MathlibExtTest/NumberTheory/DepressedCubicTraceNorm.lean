/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DepressedCubicTraceNorm

open MetaMathlibExt Polynomial

example : let p : ℚ[X] := X^3-3*X+1; let t := AdjoinRoot.root p
    Algebra.trace ℚ _ (t^2) = 6 := cubic_three_generator_trace_norm.2.2.2.1
