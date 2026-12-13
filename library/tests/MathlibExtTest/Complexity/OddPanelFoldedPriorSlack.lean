/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddPanelFoldedPriorSlack
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A symmetric orientation makes every odd-panel majority fair regardless of
-- magnitude. Nevertheless the minimizing magnitude for an even-panel tradeoff
-- can be strictly between the other two available magnitudes.
example :
    let plus := fun (p : ℝ) (m : ℕ) =>
      ∑ j∈(range (2*m+2)).filter (fun j => m<j),((2*m+1).choose j:ℝ)*p^j*(1-p)^(2*m+1-j)
    let sym := fun (b : ℝ) m => (plus ((1+b)/2) m+plus ((1-b)/2) m)/2
    let C := fun (b : ℝ) => ((1+b)/2)^4+((1-b)/2)^4-
      (13/8)*(((1+b)/2)^2+((1-b)/2)^2)
    sym (1/2) 2=1/2 ∧ sym (1/4) 2=1/2 ∧ sym (3/4) 2=1/2 ∧
      C (1/2)<C (1/4) ∧ C (1/2)<C (3/4) := by
  norm_num [sum_range_succ,Finset.sum_filter,Nat.choose]

-- For i.i.d. votes at every odd size, appending two votes only changes the outcome at the
-- two adjacent counts. Their net contribution is precisely the scaled moment
-- used in the theorem (with signed bias 2p−1).
example (k : ℕ) (p : ℝ) :
    let a := ((2*k+1).choose k:ℝ)*p^k*(1-p)^(k+1)
    let b := ((2*k+1).choose (k+1):ℝ)*p^(k+1)*(1-p)^k
    a*p^2-b*(1-p)^2=((2*k+1).choose k:ℝ)*(2*p-1)*((1-(2*p-1)^2)/4)^(k+1) := by
  intro a b
  have sym : (2*k+1).choose (k+1)=(2*k+1).choose k := by
    simpa [show 2*k+1-k=k+1 by omega] using Nat.choose_symm (n := 2*k+1) (k := k) (by omega)
  dsimp only [a,b]; rw [sym,show (1-(2*p-1)^2)/4=p*(1-p) by ring,mul_pow]
  rw [pow_succ p k,pow_succ (1-p) k]; ring
