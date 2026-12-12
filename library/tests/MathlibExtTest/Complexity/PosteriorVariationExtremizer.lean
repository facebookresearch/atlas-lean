/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PosteriorVariationExtremizer
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p l : Bool → ℝ) (pn : ∀ i, 0 ≤ p i) (total : (∑ i,p i)=1)
    (pl : ∀ i, 0 < l i) (e : ℝ) (en : 0≤e) (ep : e≤p false) :
    ∀ w : Bool → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 → (∑ i,|w i-p i|)/2≤e →
      (w true*l true)/(∑ i,w i*l i) ≤
      ((p true+e)*l true)/((p true+e)*l true+(p false-e)*l false) := by
  let d := fun b : Bool => if b then 0 else e
  have h := posterior_variation_extremizer p l pn total pl {true} true (by simp)
    (by simp) (l false) (pl false).le d
    (by intro i; cases i <;> simp [d,en,ep,pn]) (by simp [d])
    (by intro i; cases i <;> simp) (by intro i; cases i <;> simp)
  intro w hw sw dist
  have le := h.2.2.2.2 ⟨w,hw,sw,by simpa [d] using dist,rfl⟩
  simpa [d] using le
