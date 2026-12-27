/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Tolls

open Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
open Domains.Biology.CancerGenomics.BirthDeathTumourTree MeasureTheory
open scoped ENNReal

-- The grandchild's eligibility depends on its grandmother's mark. The errors nevertheless
-- have zero cross moment, in either order of the two depths.
example (s : ℕ → ℝ≥0∞) (i : ℕ) (p : List Bool) (k : Bool) {b d t : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 < b + d) (ht : 0 ≤ t) :
    (∫ w, toll s b d k t (i, p) w * toll s b d k t (i, true :: false :: p) w ∂noiseLaw 0) = 0 := by
  apply toll_orthogonal s hb hd hg k ht
  intro h
  have hlen := congrArg (fun c : Cell ↦ c.2.length) h
  simp at hlen
  omega
