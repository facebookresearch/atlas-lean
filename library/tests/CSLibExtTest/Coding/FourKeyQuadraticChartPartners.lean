/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FourKeyQuadraticChartPartners
import Mathlib.Tactic

/-! # Nonlinear partners of a four-key polynomial code

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139. Vadhan constructs evaluation words over finite fields. These labelled real charts and their identifiability are a separate question. -/

namespace FourKeyQuadraticChartPartnersTest
open Cslib.CodingTheory.ReedSolomon Cslib.CodingTheory.ReedSolomon.FourKeyQuadraticChartPartners

example : (fun i : Fin 4 ↦ (i.val:ℝ)^2) ∈ code (fun i ↦ (i.val:ℝ)) 3 :=
  mem_code_three.mpr ⟨1,0,0,fun i ↦ by ring⟩

end FourKeyQuadraticChartPartnersTest
