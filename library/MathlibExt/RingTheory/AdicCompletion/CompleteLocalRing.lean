/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

@[expose] public section

/-- A commutative local ring is complete if it is separated and complete as a module over
itself for the powers of its maximal ideal.

Source: [The Stacks Project Authors, *The Stacks Project* (Definition 10.160.1 and footnote 1,
Tag 0323)][StacksProject-a04446e5]. -/
abbrev IsLocalRing.IsComplete (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsAdicComplete (IsLocalRing.maximalIdeal R) R
