/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RarePriorUnanimityDepthLottery
import Mathlib.Tactic

open InformationTheory

-- At five possible priors, assigning positive mass to six votes loses the three-fifths guarantee.
example {I : Type} [Fintype I] (w : I → ℝ) (k : I → ℕ) (nn : ∀ i, 0 ≤ w i)
    (mass : (∑ i, w i) = 1) (six : ∃ i, 0 < w i ∧ k i = 6) :
    let p:ℝ:=2/3; let q:=1-p
    let G:=fun (j k : ℕ)=>max 0 (p^k-(p/q)^j*q^k)/(p^j*(p-q))
    ¬∀ j≤4,(3/5:ℝ)≤∑ i,w i*G j (k i) := by
  intro p q G floor
  have law:=rare_prior_unanimity_depth_lottery 2 p (by constructor <;> norm_num [p])
  have bound:=(law.2.2.2.2 w k nn mass (3/5) floor).2 (by norm_num [p])
  obtain ⟨i,wi,ki⟩:=six; have hi:=(bound i wi).2; omega
