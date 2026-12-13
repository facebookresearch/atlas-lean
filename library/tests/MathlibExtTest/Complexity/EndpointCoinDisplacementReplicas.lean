/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EndpointCoinDisplacementReplicas
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Two independent Bernoulli choices, which may be interchanged: a
-- one- or two-slot base interval followed by an optional endpoint.
-- With certain convention reuse, every effective-size mixture is
-- identical. Enumerate the actual ordered point pairs in each size.
example :
    let mass := fun (p : ℚ) (b : Bool) => if b then p else 1-p
    let slots := fun a b : Bool => 1+(if a then 1 else 0)+(if b then 1 else 0)
    let g := fun (n d : ℕ) => (∑ i ∈ range n,∑ j ∈ range n,if j=i+d then (1:ℚ) else 0)/n^2
    let mix := fun (p b : ℚ) (d k : ℕ) =>
      ∑ a,∑ c,mass p a*mass b c*(g (slots a c) d)^k
    ∀ d k,mix (1/4) (2/3) d k=mix (2/3) (1/4) d k := by
  intro mass slots g mix d k; simp only [mix,Fintype.sum_bool,mass,slots,ite_true]; ring
