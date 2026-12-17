/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Geometry.InverseAckermannInverseAckermannLevelSuccIsLittleO

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Tests for growth of the Davenport–Schinzel inverse Ackermann hierarchy

The logarithm-to-half-row and iterated-logarithm-to-logarithm ratios tend to zero.

The growth comparisons are the exercises at the end of the definition in *Computational
Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 12, p. 138.
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

open Filter
open scoped Topology

namespace CSLibExtTest.Geometry.InverseAckermannInverseAckermannLevelSuccIsLittleO

open Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

example :
    Tendsto (fun n : ℕ ↦ (Nat.clog 2 n : ℝ) / (((n + 1) / 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  simpa only [Nat.zero_add, inverseAckermannLevel_one, inverseAckermannLevel_zero] using
    (inverseAckermannLevel_succ_isLittleO 0).tendsto_div_nhds_zero

example :
    Tendsto (fun n : ℕ ↦ (inverseAckermannLevel 2 n : ℝ) / (Nat.clog 2 n : ℝ))
      atTop (𝓝 0) := by
  simpa only [inverseAckermannLevel_one] using
    (inverseAckermannLevel_succ_isLittleO 1).tendsto_div_nhds_zero

end CSLibExtTest.Geometry.InverseAckermannInverseAckermannLevelSuccIsLittleO
