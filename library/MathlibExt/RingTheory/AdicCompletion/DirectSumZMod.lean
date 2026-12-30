/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.PNat.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Intrinsic completion of a direct sum of cyclic groups

Over $\mathbb Z/p\mathbb Z$ the ideal $(p)$ becomes the zero ideal, so the intrinsic
filtration vanishes after its initial term.
-/

open scoped DirectSum

/-- **Intrinsic completion of a direct sum of groups of order $p$.**
For a prime $p$, let $A=\bigoplus_{n\ge 1}\mathbb Z/p\mathbb Z$. The canonical map
$A\to\varprojlim_m A/p^mA$ sending each element to its compatible residues is bijective.
Primality specifies the groups in the statement; the argument only uses that $pA=0$.

Source: [A. Altman and S. Kleiman, *A Term of Commutative Algebra*
(Exercise (22.19)(1), p. 134; solution, p. 235)][altman2013term]. -/
public theorem AdicCompletion.of_bijective_directSum_zmod (p : ℕ) (_hp : p.Prime) :
    Function.Bijective (AdicCompletion.of (Ideal.span {(p : ℤ)}) (⨁ _ : ℕ+, ZMod p)) := by
  apply AdicCompletion.of_bijective_iff.mpr
  apply (IsAdicComplete.map_algebraMap_iff (S := ZMod p) _ _).mp
  rw [Ideal.map_span, Set.image_singleton, map_natCast, ZMod.natCast_self,
    Ideal.span_singleton_zero]
  infer_instance
