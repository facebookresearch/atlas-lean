/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.KarpLuby.Spec

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

/-- One term and precision one give $2^5$ draws per term. -/
example : sampleExp 1 1 = 5 := by decide

/-- The empty term over no variables has one satisfying assignment, and every draw is a hit. -/
example : estimate 0 [[]] 1 [] = 1 := by decide

/-- The empty disjunction has no satisfying assignment and the estimate is zero. -/
example : estimate 3 [] 2 [] = 0 := by decide

/-- An inconsistent term never yields a hit. -/
example : estimate 2 [[(0, true), (0, false)]] 1 [] = 0 := by decide

/-- A repeated variable counts once. -/
example : termVars [(0, true), (1, false), (0, true)] = 2 := by decide

/-- A term with both polarities of a variable is inconsistent. -/
example : termConsistent [(0, true), (0, false)] = false := by decide

/-- The variable bound is checked on every literal. -/
example : varsBelow 2 [[(0, true), (1, false)]] = true := by decide

example : varsBelow 1 [[(0, true), (1, false)]] = false := by decide

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
