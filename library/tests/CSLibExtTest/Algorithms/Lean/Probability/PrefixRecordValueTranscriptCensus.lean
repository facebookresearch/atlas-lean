/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.PrefixRecordValueTranscriptCensus
public meta import CSLibExt.Algorithms.Lean.Probability.PrefixRecordValueTranscriptCensus

open RecordValues
#guard ways 4 0 0 [3,3,3,4] == 2
#guard ways 4 0 0 [2,2,2,4] == 0
