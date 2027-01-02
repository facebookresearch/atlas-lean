/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeReportResponseCompliance
import Mathlib.Tactic

open InformationTheory

-- If the double-success bin is three times the single-success bin, the
-- quarter-probability class is absent, regardless of the endpoint counts.
example (a b c d t : ℝ)
    (one : 3*((1/4)*(3/4)^2*b+(3/4)*(1/4)^2*c)=t)
    (two : 3*((1/4)^2*(3/4)*b+(3/4)^2*(1/4)*c)=3*t) : b=0 := by
  have h := (three_report_response_compliance.1 (a+(3/4)^3*b+(1/4)^3*c) t (3*t)
    (d+(1/4)^3*b+(3/4)^3*c)).1 a b c d
  have z := (h.mp (by simp only [Prod.mk.injEq]; exact ⟨True.intro,one,two,True.intro⟩)).2.1
  linarith only [z]
