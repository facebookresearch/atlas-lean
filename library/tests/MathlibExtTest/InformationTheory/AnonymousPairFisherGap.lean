/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AnonymousPairFisherGap
import Mathlib.Tactic

open Finset InformationTheory

-- Even with identical sampling laws, positive on both symbols, hiding the labels by a fresh
-- independent fair swap loses directional information
-- for a centered nonconstant score on the first channel and a zero score on the second.
example : let p := fun _ : Bool => (1 / 2 : ℝ)
    let s := fun b : Bool => if b then (1 : ℝ) else -1
    let w := fun i j => p i * p j
    (∑ i, ∑ j, (w i j * s i + w j i * s j)^2 / (2 * (w i j + w j i))) <
      ∑ i, ∑ j, w i j * (s i)^2 := by
  intro p s w
  have cert := anonymous_pair_fisher_gap p p s (fun _ => 0)
    (by intro i; norm_num [p]) (by intro i; norm_num [p])
  have strict := lt_of_le_of_ne cert.2.1 (fun eq => by
    have bad := cert.2.2.mp eq true false
    norm_num [s] at bad)
  simpa [w] using strict
