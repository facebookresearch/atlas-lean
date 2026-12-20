/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ExcessToAverageQuantization

open InformationTheory

-- The first-moment endpoint with a possibly loose failure budget remains valid.
example (p : PMF Bool) (d : Bool → Bool → ℝ) (hd : ∀ x y, 0 ≤ d x y) {D : ℝ}
    (h : (∑ x, if D < d x false then (p x).toReal else 0) ≤ 1) :=
  excess_to_average_quantization p (fun _ => (0 : Fin 1)) (fun _ => false) d hd true
    (D := D) (ε := 1) (r := 1) le_rfl le_rfl h
