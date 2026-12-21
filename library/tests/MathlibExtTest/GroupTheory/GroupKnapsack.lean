/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import MathlibExt.GroupTheory.GroupKnapsack

open GroupKnapsack

example {G : Type*} [Group G] (target : G) :
    NatSolvable (n := 0) (fun _ => (1 : G)) target ↔ target = 1 := by
  unfold NatSolvable
  constructor
  · rintro ⟨_, hx⟩
    simpa only [List.ofFn_zero, List.prod_nil] using hx.symm
  · intro h
    refine ⟨fun _ => 0, ?_⟩
    simpa only [List.ofFn_zero, List.prod_nil] using h.symm

-- Interpret signed words and multiply their values in input order, without commutativity.
example {A : Type*} {G : Type*} [Group G] (φ : FreeGroup A →* G)
    (words : Fin 2 → List (A × Bool)) :
    NatSolvable (fun i => φ (FreeGroup.mk (words i)))
      (φ (FreeGroup.mk (words 0)) * φ (FreeGroup.mk (words (Fin.succ 0)))) := by
  unfold NatSolvable
  refine ⟨fun _ => 1, ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, pow_one, mul_one]

example :
    IntSolvable (n := 1) (fun _ => Multiplicative.ofAdd (1 : ℤ))
      (Multiplicative.ofAdd (-1 : ℤ)) := by
  unfold IntSolvable
  refine ⟨fun _ => -1, ?_⟩
  have h : Multiplicative.ofAdd (1 : ℤ) ^ (-1 : ℤ) = Multiplicative.ofAdd (-1 : ℤ) := by
    simp
  simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] using h

example :
    ¬ NatSolvable (n := 1) (fun _ => Multiplicative.ofAdd (1 : ℤ))
      (Multiplicative.ofAdd (-1 : ℤ)) := by
  unfold NatSolvable
  rintro ⟨x, hx⟩
  have hpow : Multiplicative.ofAdd (1 : ℤ) ^ x 0 = Multiplicative.ofAdd (-1 : ℤ) := by
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] using hx
  have h := congrArg (Multiplicative.toAdd : Multiplicative ℤ → ℤ) hpow
  change (x 0 : ℤ) * 1 = -1 at h
  omega

-- The second equation forces both powered factors in the first equation to be `1`.
example {G : Type*} [Group G] (g c : G) (hc : c ≠ 1) :
    ¬ ExponentSystemSolvable [[.pow g (), .const c, .pow g ()], [.pow g ()]] := by
  unfold ExponentSystemSolvable
  rintro ⟨x, hx⟩
  have hpow : g ^ x () = 1 := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ExponentFactor.eval,
      mul_one] using hx [.pow g ()] (by simp)
  apply hc
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ExponentFactor.eval,
    hpow, one_mul, mul_one] using hx [.pow g (), .const c, .pow g ()] (by simp)
