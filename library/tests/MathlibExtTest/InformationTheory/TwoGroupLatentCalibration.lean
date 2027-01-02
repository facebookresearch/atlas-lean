/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoGroupLatentCalibration
import Mathlib.Tactic

open Real InformationTheory

-- Opposing readouts can have negative covariance in both groups. The observed
-- summaries still identify the latent-one proportions as 1/4 and 3/4.
example (p q a b c d : ℝ) (ord : p < q) (ab : a ≠ b) (cd : c ≠ d) :
    let X := fun s => (1-s)*a+s*b
    let Y := fun s => (1-s)*c+s*d
    let V := fun s => (1-s)*a*c+s*b*d-X s*Y s
    X p = 3/8 → X q = 5/8 → Y p = 5/8 → Y q = 3/8 →
      V p = -3/64 → V q = -3/64 → p = 1/4 ∧ q = 3/4 := by
  intro X Y V xp xq yp yq vp vq
  let U := X q-X p; let W := Y q-Y p
  let K := (V q-V p)/(U*W)
  let D := 1/sqrt (4*(V p/(U*W))+(1+K)^2)
  let P := (1-D*(1+K))/2
  have h := two_group_latent_calibration p q a b c d ord ab cd
  have h₁ : P = p := h.2.2.1; have h₂ : P+D=q := h.2.2.2.1
  have u : U = 1/4 := by dsimp only [U]; rw [xq,xp]; norm_num
  have w : W = -1/4 := by dsimp only [W]; rw [yq,yp]; norm_num
  have k : K=0 := by dsimp only [K]; rw [vq,vp,sub_self,zero_div]
  have delta : D=1/2 := by dsimp only [D]; rw [vp,u,w,k]; norm_num
  have first : P=1/4 := by dsimp only [P]; rw [delta,k]; norm_num
  constructor <;> linarith only [first,delta,h₁,h₂]
