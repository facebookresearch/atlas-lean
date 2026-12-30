/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LikelihoodPriorExponentEquivalence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open InformationTheory Finset

-- When every observation law is the same, both labels maximize likelihood. Breaking ties
-- against the prior makes the finite-block multiplicative factor exactly sharp.
example : let p := fun i : Bool => if i then (3/4:ℝ) else 1/4
    let L := fun (_ : ℕ) (_ : Unit) (_ : Bool) => (1:ℝ)
    let ml := fun (_ : ℕ) (_ : Unit) => false
    let mp := fun (_ : ℕ) (_ : Unit) => true
    let err := fun (g : ℕ → Unit → Bool) (n : ℕ) =>
      ∑ x : Unit, ∑ i : Bool, if g n x=i then 0 else p i*L n x i
    (∀ n,err ml n=3*err mp n) ∧ Filter.Tendsto
      (fun n : ℕ => (Real.log (err ml n)-Real.log (err mp n))/(n:ℝ)) Filter.atTop (nhds 0) := by
  intro p L ml mp err
  have h := likelihood_prior_exponent_equivalence p (l := 1/4) (u := 3/4) (by norm_num)
    (by norm_num) (fun i => by cases i <;> norm_num [p]) L (by simp [L]) ml mp
    (by simp [L]) (fun n x i => by cases i <;> norm_num [mp,L,p])
  exact ⟨by intro n;norm_num [err,ml,mp,p,L,Fintype.sum_bool],
    h.2 (by intro n;norm_num [mp,p,L,Fintype.sum_bool])⟩
