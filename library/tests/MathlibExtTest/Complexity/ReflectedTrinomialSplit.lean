/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReflectedTrinomialSplit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial in
example (G : ℝ[X]) (a b c : ℝ) (tot : a+b+c=1) :
    let F := (C (1/2)+C (1/2)*X : ℝ[X]); let P := fun a b c : ℝ => C a+C b*X+C c*X^2
    (G*P a b c=F*P (1/2) (1/3) (1/6) ∧ G*P c b a=F*P (1/6) (1/3) (1/2)) ↔
      G=F ∧ a=1/2 ∧ b=1/3 ∧ c=1/6 := by
  intro F P; have nz : F≠0 := by
    intro e; have z := congrArg (fun f : ℝ[X] => f.eval 0) e; norm_num [F] at z
  have h := (reflected_trinomial_split F G nz (1/2) (1/3) (1/6) a b c
    (by norm_num) (by norm_num) tot (by norm_num)).1
  constructor
  · rintro ⟨u,v⟩; obtain ⟨g,i,j,k⟩ := h.mp ⟨u.symm,v.symm⟩; exact ⟨g.symm,i.symm,j.symm,k.symm⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩
