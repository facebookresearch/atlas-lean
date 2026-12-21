/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.PUnit
public import MathlibExt.GroupTheory.ExponentialGroup

@[expose] public section

/-- The trivial action of any ring on the trivial group. -/
def trivialAAction (A : Type) [Ring A] : ExponentialGroup.AAction A PUnit where
  pow _ _ := 1
  pow_one _ := rfl
  pow_zero _ := rfl
  one_pow _ := rfl
  pow_add _ _ _ := rfl
  pow_mul _ _ _ := rfl
  conj_pow _ _ _ := rfl
  comm_pow _ _ _ _ := rfl

/-- The trivial action sends every element to the identity. -/
example (A : Type) [Ring A] (g : PUnit) (α : A) :
    (trivialAAction A).pow g α = 1 := rfl

/-- The trivial action satisfies `g^1 = g`. -/
example (A : Type) [Ring A] (g : PUnit) :
    (trivialAAction A).pow g 1 = g :=
  (trivialAAction A).pow_one g
