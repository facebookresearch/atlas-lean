/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Passage

/-!
# Degenerate limits of weighted gradients

A vanishing density makes a weakly convergent weighted product converge weakly to zero
without requiring the unweighted derivative to vanish.
-/

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

example {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : ℕ → X → ℝ} {u v : X → ℝ} (hf : StrongTwo μ f (fun _ => 0))
    (hg : WeakTwo μ g u) (h : WeakTwo μ (fun i x => f i x * g i x) v) :
    WeakTwo μ (fun i x => f i x * g i x) (fun _ => 0) := by
  simpa only [zero_mul] using hg.identify hf h
