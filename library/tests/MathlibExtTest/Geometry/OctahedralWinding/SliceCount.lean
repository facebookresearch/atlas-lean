/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.SliceCount
import Mathlib.Tactic

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open scoped ContDiff

-- An empty fiber arbitrarily near zero would contradict the computed count.
example {a b p q : Coord 3} {R : ℝ} {φ : Coord 3 → ℝ} {N T : Coord 3 → Coord 3}
    {f : Coord 4 → Coord 4} (H : Poles φ N T p q) (hab : a ≤ b) (hR : 0 ≤ R)
    (hp : Icc a b ∈ 𝓝 p) (hq : Icc a b ∈ 𝓝 q)
    (hf : ∀ z ∈ Icc (put 0 a) (put R b), ContDiffAt ℝ ∞ f z)
    (hbase : ∀ x, f (put 0 x) = put (φ x) (N x))
    (hside : ∀ z ∈ Icc (put 0 a) (put R b), z 0 = R ∨ EndCoord a b (rest z) → f z 0 ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : Coord 4), ∃ z ∈ Icc (put 0 a) (put R b), f z = y := by
  filter_upwards [slice_count H hab hR hp hq hf hbase hside] with y hy
  by_contra! he
  have h := hy ∅ (fun z => by
    simp only [Finset.notMem_empty, false_iff]
    exact fun h => he z h.1 h.2) (by simp)
  simp at h
