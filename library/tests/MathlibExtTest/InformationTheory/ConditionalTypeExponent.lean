/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionalTypeExponent

open InformationTheory Finset Real MathlibExt.InformationTheory.MethodOfTypes

-- For one specified conditional-type pair, the upper bound has no counting factor,
-- even when the two input letters occur different numbers of times.
example (n : Bool → ℕ) (hn : ∀ i, 0<n i) (q : Bool → Bool → ℝ) (hq : ∀ i y,0<q i y)
    (qn : ∀ i, ∑ y,q i y=1) (t : (i : Bool) → Sym Bool (n i)) :
    (∑ w : (i : Bool) → Fin (n i) → Bool, if (fun i => seqType (w i))=t
      then ∏ i, ∏ j, q i (w i j) else 0) ≤
      exp (-(∑ i, (n i:ℝ) * ∑ y, empirical (t i) y * log (empirical (t i) y/q i y))) := by
  obtain ⟨_,u,hu,_,_,upper,_⟩ := conditional_type_exponent n hn q hq qn {t} (by simp)
  have e : u=t := mem_singleton.mp hu
  subst u
  simpa only [mem_singleton,card_singleton,Nat.cast_one,one_mul] using upper
