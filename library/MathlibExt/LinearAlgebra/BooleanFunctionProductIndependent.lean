/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.Ring

/-!
# Linear independence of products of Boolean functions

If `f 0, …, f (k-1)` are linearly independent `ZMod 2`-valued functions on `{0,1}^r` and
`g 0, …, g (l-1)` are linearly independent on `{0,1}^s`, then the products `(x, y) ↦ f i x * g j y` are
linearly independent on `{0,1}^r × {0,1}^s`.

## Main declarations

* `linearIndependent_boolFun_mul`
-/

@[expose] public section

open scoped BigOperators

/-- Products `(x, y) ↦ f i x * g j y` of linearly independent families of `ZMod 2`-valued Boolean
functions are linearly independent. -/
theorem linearIndependent_boolFun_mul
    (r s k l : ℕ)
    (f : Fin k → (Fin r → Bool) → ZMod 2)
    (g : Fin l → (Fin s → Bool) → ZMod 2)
    (hf : LinearIndependent (ZMod 2) f)
    (hg : LinearIndependent (ZMod 2) g) :
    LinearIndependent (ZMod 2)
      (fun p : Fin k × Fin l => fun q :
          (Fin r → Bool) × (Fin s → Bool) =>
        f p.1 q.1 * g p.2 q.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hxy (x : Fin r → Bool) (y : Fin s → Bool) :
      (∑ p : Fin k × Fin l,
        c p * (f p.1 x * g p.2 y)) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] using congrFun hc (x, y)
  have hfy (y : Fin s → Bool) :
      (∑ i : Fin k,
        (∑ j : Fin l, c (i, j) * g j y) • f i) = 0 := by
    apply funext
    intro x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    calc
      ∑ i : Fin k, (∑ j : Fin l, c (i, j) * g j y) * f i x =
          ∑ i : Fin k, ∑ j : Fin l,
            c (i, j) * (f i x * g j y) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ p : Fin k × Fin l,
          c p * (f p.1 x * g p.2 y) := by
        rw [Fintype.sum_prod_type]
      _ = 0 := hxy x y
  have hai (y : Fin s → Bool) (i : Fin k) :
      (∑ j : Fin l, c (i, j) * g j y) = 0 := by
    exact
      (Fintype.linearIndependent_iff.mp hf
        (fun i => ∑ j : Fin l, c (i, j) * g j y)
        (hfy y) i)
  have hgi (i : Fin k) :
      (∑ j : Fin l, c (i, j) • g j) = 0 := by
    apply funext
    intro y
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] using hai y i
  simpa using
    (Fintype.linearIndependent_iff.mp hg
      (fun j => c (p.1, j)) (hgi p.1) p.2)
