/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityRepeatAllocation
import MathlibExt.Probability.Distributions.BinomialTail
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Direct majority decoding with independent identically distributed symmetric errors at
-- accuracy 3/4, with fair randomization on ties. One extra read at a one- or three-read site
-- buys nothing. A three/three split beats one/five for two independent hidden signs.
example :
    let win := fun n : ℕ => ∑ j∈range (n+1),(n.choose j:ℚ)*(3/4)^j*(1/4)^(n-j)*
      (if n<2*j then 1 else if n=2*j then 1/2 else 0)
    let adv := fun n => 2*win n-1
    win 1=win 2 ∧ win 3=win 4 ∧ adv 1*adv 5<(adv 3)^2 ∧ (adv 4)^3<(adv 3)^2*adv 6 := by
  norm_num [sum_range_succ,Nat.choose]

-- For every panel size this calculation links the abstract pair increments
-- to the actual binomial majority (not merely a few numerical panel sizes).
open ProbabilityTheory in
example (p : ℝ) (k : ℕ) :
    let n := 2*k+1; let C := (n.choose k:ℝ)
    let win := fun r : ℕ => binomTail (2*r+1) (r+1) p
    win (k+1)-win k=C*(2*p-1)*(p*(1-p))^(k+1) ∧
      binomTail (n+1) (k+2) p+(((n+1).choose (k+1):ℝ)*p^(k+1)*(1-p)^(k+1))/2=win k := by
  intro n C win
  have sym : n.choose (k+1)=n.choose k := by
    simpa [show n-k=k+1 by dsimp [n]; omega] using
      Nat.choose_symm (n := n) (k := k) (by dsimp [n]; omega)
  have pas : ((n+1).choose (k+1):ℝ)=2*C := by
    rw [Nat.choose_succ_succ,sym]; push_cast; dsimp [C]; ring
  have d0 := binomTail_eq_mass_add_of_le (n := n) (k := k+1) (by dsimp [n]; omega) p
  have d1 := binomTail_succ_trials n (k+1) p; have d2 := binomTail_succ_trials (n+1) (k+1) p
  have shift : n-(k+1)=k := by dsimp [n]; omega
  have shift' : n+1-(k+1)=k+1 := by dsimp [n]; omega
  rw [shift,sym] at d0 d1; rw [shift',pas] at d2
  change binomTail (n+1+1) (k+2) p-binomTail n (k+1) p=_ ∧ _
  rw [mul_pow,pas]; dsimp only [win]; change _ ∧ _=binomTail n (k+1) p
  rw [d2,d1,d0]; dsimp only [C]; rw [pow_succ (1-p) k,pow_succ p k]; constructor <;> ring
