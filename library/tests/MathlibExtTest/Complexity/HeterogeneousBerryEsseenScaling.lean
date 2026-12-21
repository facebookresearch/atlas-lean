/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HeterogeneousBerryEsseenScaling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Set Real

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (X i)) (ind : iIndepFun X P) (s : Finset ℕ)
    (mom : ∀ i∈s, MemLp (X i) 3 P) (hv : 0 < ∑ i∈s, Var[X i; P]) :
    let m := ∑ i∈s, ∫ ω,X i ω ∂P
    |P.real {ω | ∑ i∈s,X i ω ≤ m} - 1/2| ≤
      42*(∑ i∈s,∫ ω,|X i ω-(∫ z,X i z ∂P)|^3 ∂P)/(sqrt (∑ i∈s,Var[X i; P]))^3 := by
  intro m
  have h := heterogeneous_berry_esseen_scaling P X meas ind s mom hv m
  have ne : (∑ i∈s,Var[X i; P]).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  rw [cdf_gaussianReal_eq_std _ _ ne] at h
  simpa only [m,sub_self,zero_div,cdf_gaussianReal_zero] using h
