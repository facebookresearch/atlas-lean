/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.RuleProfiles
public import Domains.Games.Go.PlayoutBackend

@[expose] public section

/-! Standalone Go rules and game semantics: boards, states, legal transitions,
capture, repetition, passes, scoring and the associated game specification.
No concrete five-by-five strategy or solver certificate is imported here.
-/
