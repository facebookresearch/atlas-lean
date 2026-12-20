/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

/-!
# Finiteness of a place box of S-units

We use the place formula for multiplicative height. At complex places the normalized
absolute value is the square of the complex modulus. At finite places outside the given finite set
$S$ the height factors equal one, leaving only finitely many factors to bound.
-/

namespace MathlibExt.NumberTheory
open NumberField Height Finset

/-- **Only finitely many number-field S-units lie in a fixed bounded place box.**
Here $S$ consists of all infinite places and the indicated finite places. Precisely, for real
$0<c<C$, the units $x$ of $K$ with $c\le v(x)^{m_v}\le C$ at every infinite place $v$ (where
$m_v$ is the multiplicity of $v$, so $v(x)^{m_v}$ is the normalized absolute value, the square
of the modulus at complex places), $c\le v(x)\le C$ at every finite place in $S$, and
$v(x)=1$ at every other finite place form a finite set. The hypotheses $0<c$ and $c<C$ are
the source's; the proof does not use them.

Source: Pete L. Clark, *Algebraic Number Theory II: Valuations, Local Fields and Adeles*,
Lemma 3.21, p. 107 (not read; unverified). This is the number-field specialization of the
global-field lemma. -/
public theorem bounded_s_unit_place_box_finite (K : Type*) [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (c C : ℝ) (_hc : 0 < c) (_hC : c < C) :
    {x : Kˣ | (∀ v : InfinitePlace K, (v (x : K))^v.mult ∈ Set.Icc c C) ∧
      (∀ v ∈ S, v (x : K) ∈ Set.Icc c C) ∧ ∀ v : FinitePlace K, v ∉ S → v (x : K) = 1}.Finite := by
  classical
  let B := (∏ _v : InfinitePlace K, max C 1) * ∏ _v ∈ S, max C 1
  refine ((finite_setOfPred_mulHeight₁_le K B).preimage Units.val_injective.injOn).subset ?_
  intro x hx
  change mulHeight₁ (x : K) ≤ B
  rw [NumberField.mulHeight₁_eq, finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
    intro v hv; by_contra hn; exact hv (by simp [hx.2.2 v hn]))]
  apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_right zero_le_one)
    (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_right zero_le_one)
  · apply prod_le_prod₀ (fun _ _ ↦ by positivity); intro v _
    by_cases h : v (x : K) ≤ 1
    · simp [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]; exact (hx.1 v).2.trans (le_max_left ..)
  · exact prod_le_prod₀ (fun _ _ ↦ le_max_of_le_right zero_le_one)
      (fun v hv ↦ max_le_max_right 1 (hx.2.1 v hv).2)

end MathlibExt.NumberTheory
