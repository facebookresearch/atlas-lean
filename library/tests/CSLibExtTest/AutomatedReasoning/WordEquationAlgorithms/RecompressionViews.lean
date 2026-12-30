/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.RecompressionViews

open Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

example : CutView [true, true] = ([true, true], [], []) := by decide

example : CutView [true, true, false, true] = ([true, true], [false], [true]) := by decide

example : PopView {false} {true} [true, false] = ([true], [], [false]) := by decide

example : PopView {false} {true} [true] = ([true], [], []) := by decide

example : PopView {false} {true} [false, true] = ([], [false, true], []) := by decide
