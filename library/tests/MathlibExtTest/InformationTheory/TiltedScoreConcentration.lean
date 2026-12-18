/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TiltedScoreConcentration

open InformationTheory Real MeasureTheory

-- Tilting a real observation can expel the opposite tail without an atom at an endpoint.
example (P : Measure ℝ) [IsProbabilityMeasure P] (h : ∀ t : ℝ, Integrable (fun x => exp (t*x)) P)
    (hpos : 0 < P.real {x | (1:ℝ) < x}) :=
  (tilted_score_concentration P id measurable_id h (by norm_num : (0:ℝ) < 1)).1 hpos
