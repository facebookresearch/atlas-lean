/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TriangleDisjointness

open MathlibExt.Computability.CommunicationComplexity Finset

-- A single common label survives even when its step is zero (the vertex classes stay distinct).
example : ∃ a b c : ℤ,
    (a,b) ∈ ({(0,0)} : Finset (ℤ × ℤ)).image (fun p => (p.1,p.1+p.2)) ∧
    (b,c) ∈ ({(0,0)} : Finset (ℤ × ℤ)).image (fun p => (p.1+p.2,p.1+2*p.2)) ∧
    (a,c) ∈ ({(0,0)} : Finset (ℤ × ℤ)).image (fun p => (p.1,p.1+2*p.2)) := by
  apply (triangle_iff_common_label ({0} : Set ℤ) (by simp) _ _ _ (by simp)).2
  simp
