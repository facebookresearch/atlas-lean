/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.RecompressionScans

open Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

private abbrev a : Letter Bool := .inl false
private abbrev b : Letter Bool := .inl true
private abbrev x : Letter Bool ⊕ Unit := .inr ()

example : PairScan [[a, b], [b, a]] 3 5 [.inl b, .inl a, x, .inl a, .inl b] =
    [.inl (.inr 4), x, .inl (.inr 3)] := by decide

example : PairScan [[a, b]] 0 3 [.inl a, x, .inl b] = [.inl a, x, .inl b] := by decide

example : BlockKeys 5 [.inl a, .inl a, x, .inl a, .inl a] = [(a, 2), (a, 2)] := by decide

example : BlockScan [(a, 2), (a, 3)] 1 6 [.inl a, .inl a, .inl a, x, .inl a, .inl a] =
    [.inl (.inr 2), x, .inl (.inr 1)] := by decide

example : BlockScan [(a, 2)] 0 4 [.inl a, .inl a, .inl a, x] =
    [.inl a, .inl a, .inl a, x] := by decide
