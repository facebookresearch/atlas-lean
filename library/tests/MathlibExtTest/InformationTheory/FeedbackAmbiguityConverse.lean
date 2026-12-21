/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FeedbackAmbiguityConverse

open InformationTheory Finset

-- All messages have the same possible output: after three uses both messages survive.
example := (feedback_ambiguity_converse (M := Bool) (X := Unit) (Y := Unit)
  (fun _ _ => true) (fun _ _ => ()) (θ := 1) (by norm_num)
  (by intro p _ pn; exact ⟨(),by simpa using pn.ge⟩) 3).1
