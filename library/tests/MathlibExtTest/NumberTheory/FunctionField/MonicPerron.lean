/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionField.MonicPerron

/-!
# Tests for Perron's formula over a finite field

A single monic polynomial of degree `m` contributes exactly when `m ≤ n`, including at `n = 0`.
-/

open Polynomial MetaMathlibExt

example {F : Type*} [Field F] [Finite F] {p : F[X]} (hp : p.Monic) (n : ℕ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 * Real.pi * Complex.I)⁻¹ •
        (∮ u in C(0, ρ), u ^ p.natDegree / (u ^ n * (1 - u)) * u⁻¹) =
      if p.natDegree ≤ n then (1 : ℂ) else 0 := by
  classical
  let a : F[X] → ℂ := fun f => if f = p then 1 else 0
  let q : {f : F[X] // f.Monic} := ⟨p, hp⟩
  have hne (f : {f : F[X] // f.Monic}) (hf : f ≠ q) : a f = 0 :=
    ite_eq_right (fun h => hf (Subtype.ext h))
  have hs : Summable fun f : {f : F[X] // f.Monic} => ‖a f‖ * ρ ^ (f : F[X]).natDegree := by
    refine summable_of_ne_finset_zero (s := {q}) fun f hf => ?_
    simp [hne f (by simpa using hf)]
  have hA (u : ℂ) : (∑' f : {f : F[X] // f.Monic}, a f * u ^ (f : F[X]).natDegree) =
      u ^ p.natDegree := by
    rw [tsum_eq_single q (fun f hf => by simp [hne f hf])]
    simp [a, q]
  have h := monic_perron_formula a hρ0 hρ1 hs n
  simp_rw [hA] at h
  rw [← h, finsum_mem_def, finsum_eq_single _ p]
  · simp [Set.indicator, hp, a]
  · intro f hf
    simp [Set.indicator, a, hf]
