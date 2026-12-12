/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricBatchZeroInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let P := fun z : ℝ => 1/(2-z)
    let Q := fun z : ℝ => (3+4*z)/(12-5*z)
    let G := fun r z : ℝ => (1-r)*z/(1-r*z)
    let H := fun r (p : ℝ → ℝ) x => (G r (p x)-G r (p 0))/(1-G r (p 0))
    P 0≠Q 0 ∧ (∀ z∈Set.Icc (0:ℝ) 1,H (1/2) P z=H (1/2) Q z) ∧
      H (2/3) P (1/2)≠H (2/3) Q (1/2) := by
  intro P Q G H; refine ⟨by norm_num [P,Q],?_,by norm_num [P,Q,G,H]⟩
  have frac (N D : ℝ) (d : D≠0) (h : 2*D-N≠0) : G (1/2) (N/D)=N/(2*D-N) := by
    have k : 1-(1/2)*(N/D)=(2*D-N)/(2*D) := by field_simp [d]
    dsimp only [G]; rw [k]; field_simp [d,h]; ring
  intro z hz; have dp : 2-z≠0 := by linarith only [hz.2]
  have dq : 12-5*z≠0 := by linarith only [hz.2]
  have e : 3-2*z≠0 := by linarith only [hz.2]
  have q : 21-14*z≠0 := by linarith only [hz.2]
  dsimp only [H,P,Q]; rw [frac 1 (2-z) dp (by linarith only [hz.2]),
    frac (3+4*z) (12-5*z) dq (by linarith only [hz.2])]
  rw [show 2*(2-z)-1=3-2*z by ring,show 2*(12-5*z)-(3+4*z)=21-14*z by ring]
  have gp : G (1/2) (1/(2-0))=1/3 := by norm_num [G]
  have gq : G (1/2) ((3+4*0)/(12-5*0))=1/7 := by norm_num [G]
  rw [gp,gq,show 21-14*z=7*(3-2*z) by ring]
  generalize hv : 3-2*z=t at e ⊢
  field_simp [e]; nlinarith only [hv]
