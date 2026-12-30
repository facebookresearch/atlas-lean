/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Representatives

/-!
# Unit scaling and reversed time

With unit scaling the Laplacian representative is the difference of rate and force.
In physical time the derivative has the opposite sign to the backward rate.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

variable {Ω : Set (E 3)} {u v F : SpaceTimeL2 Ω 1} {g : Fin 3 → SpaceTimeL2 Ω 1}

example (h : WeakGrad u g) (e : Elliptic 1 v g F) :
    HasNeumannLaplacian Ω 1 u (fun j => ⇑(g j)) ⇑(v - F : SpaceTimeL2 Ω 1) := by
  have he := elliptic_iff (v := v) (F := F) (u := u) (g := g) one_pos
    EventuallyEq.rfl (fun _ => EventuallyEq.rfl) EventuallyEq.rfl
  simpa using he.mp ⟨h, by simpa using e⟩

example (h : Backward u v) : HasWeakTimeDerivTerminal Ω 1 u (fun z => -v z) 0 :=
  (backward_iff (u := u) EventuallyEq.rfl (Lp.coeFn_neg v)).mp h
