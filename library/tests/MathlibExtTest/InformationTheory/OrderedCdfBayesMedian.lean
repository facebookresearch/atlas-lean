/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OrderedCdfBayesMedian
import Mathlib.Tactic

open Finset InformationTheory

-- Three ordered CDF profiles yield a unique compromise that is not any input profile.
example : let a : Fin 3 → ℝ := ![0,0,1]
    let b : Fin 3 → ℝ := ![0,1,1]
    let c : Fin 3 → ℝ := ![1/2,1/2,1/2]
    let m : Fin 3 → ℝ := ![0,1/2,1]
    ∀ f : Fin 3 → ℝ, (∑ i, (|f i-a i| + |f i-b i| + |f i-c i|)) = 2 ↔ f=m := by
  intro a b c m
  have h := ordered_cdf_bayes_median a b c (fun _ => 1) (by intros; norm_num)
    ⟨by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [a] at *,
     by intro i; fin_cases i <;> norm_num [a,Set.mem_Icc]⟩
    ⟨by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [b] at *,
     by intro i; fin_cases i <;> norm_num [b,Set.mem_Icc]⟩
    ⟨by intro i j _; fin_cases i <;> fin_cases j <;> norm_num [c],
     by intro i; fin_cases i <;> norm_num [c,Set.mem_Icc]⟩
  have med : (fun i => max (min (a i) (b i)) (min (max (a i) (b i)) (c i))) = m := by
    funext i; fin_cases i <;> norm_num [a,b,c,m]
  have rangeSum : (∑ i, (max (max (a i) (b i)) (c i)-min (min (a i) (b i)) (c i))) = 2 := by
    norm_num [a,b,c,Fin.sum_univ_three]
  intro f; have eq := (h.2.2 f).2.2
  simpa only [one_mul,med,rangeSum] using eq
