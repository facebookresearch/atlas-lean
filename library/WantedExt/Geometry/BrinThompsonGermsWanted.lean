/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.EventuallyPeriodicSequence
public import MathlibExt.GroupTheory.BrinThompsonGroup
public import Mathlib

@[expose] public section

namespace WantedExt.Geometry.BrinThompsonGermsWanted

open BrinThompson
open Filter Topology QuotientGroup

def stabilizerInter (n : ℕ) (x : Cube n) : Subgroup (Cube n ≃ₜ Cube n) :=
  MulAction.stabilizer (Cube n ≃ₜ Cube n) x ⊓ BrinThompson.group n

def germTrivialSet (n : ℕ) (x : Cube n) : Set ↥(stabilizerInter n x) :=
  {f | ∀ᶠ y in 𝓝 x, (f.val : Cube n ≃ₜ Cube n) y = y}

theorem germTrivialSet_one_mem (n : ℕ) (x : Cube n) :
    (1 : ↥(stabilizerInter n x)) ∈ germTrivialSet n x := by
  simp only [germTrivialSet, Set.mem_ofPred_eq]
  have h : ∀ y : Cube n,
      ((1 : ↥(stabilizerInter n x)).val : Cube n ≃ₜ Cube n) y = y := by
    intro y
    have h1 : ((1 : ↥(stabilizerInter n x)).val : Cube n ≃ₜ Cube n) = 1 :=
      Subgroup.coe_one _
    rw [h1]
    exact Homeomorph.one_apply y
  exact Filter.Eventually.of_forall h

theorem germTrivialSet_mul_mem (n : ℕ) (x : Cube n)
    {a b : ↥(stabilizerInter n x)} (ha : a ∈ germTrivialSet n x)
    (hb : b ∈ germTrivialSet n x) :
    a * b ∈ germTrivialSet n x := by
  simp only [germTrivialSet, Set.mem_ofPred_eq] at ha hb ⊢
  have hco : ((a * b : ↥(stabilizerInter n x)).val : Cube n ≃ₜ Cube n) =
      (a.val : Cube n ≃ₜ Cube n) * (b.val : Cube n ≃ₜ Cube n) :=
    Subgroup.coe_mul _ _ _
  rw [hco]
  have h := ha.and hb
  refine h.mono fun y hy => ?_
  obtain ⟨hay, hby⟩ := hy
  rw [Homeomorph.mul_apply, hby, hay]

theorem germTrivialSet_inv_mem (n : ℕ) (x : Cube n)
    {a : ↥(stabilizerInter n x)} (ha : a ∈ germTrivialSet n x) :
    a⁻¹ ∈ germTrivialSet n x := by
  simp only [germTrivialSet, Set.mem_ofPred_eq] at ha ⊢
  have hco : ((a⁻¹ : ↥(stabilizerInter n x)).val : Cube n ≃ₜ Cube n) =
      (a.val : Cube n ≃ₜ Cube n)⁻¹ :=
    Subgroup.coe_inv _ _
  rw [hco]
  refine ha.mono fun y hy => ?_
  rw [Homeomorph.inv_apply]
  have h : (a.val : Cube n ≃ₜ Cube n) y = y := hy
  have h2 : (a.val : Cube n ≃ₜ Cube n).symm
      ((a.val : Cube n ≃ₜ Cube n) y) = y :=
    (a.val : Cube n ≃ₜ Cube n).symm_apply_apply y
  rw [h] at h2
  exact h2

def germTrivial (n : ℕ) (x : Cube n) : Subgroup ↥(stabilizerInter n x) where
  carrier := germTrivialSet n x
  one_mem' := germTrivialSet_one_mem n x
  mul_mem' := germTrivialSet_mul_mem n x
  inv_mem' := germTrivialSet_inv_mem n x

noncomputable def numEventuallyPeriodicCoords (n : ℕ) (x : Cube n) : ℕ :=
  Nat.card {i : Fin n // MetaMathlibExt.IsEventuallyPeriodic (x i)}

/-- **Germs of the Brin–Thompson action at a point are ℤ^r.** Let `n > 0` and
`x : Cube n`, where `Cube n = Fin n → ℕ → Bool` is `n` copies of the Cantor space
of infinite binary sequences. Let `stabilizerInter n x` be the subgroup of
`nV = BrinThompson.group n` fixing `x`, and `germTrivial n x` the subgroup acting
as the identity on a neighbourhood (`𝓝 x`) of `x`. The quotient
`stabilizerInter n x ⧸ germTrivial n x` is the group of germs at `x`, with
multiplication induced by composition. Let `r = numEventuallyPeriodicCoords n x`
count the coordinates `i` with `IsEventuallyPeriodic (x i)`. Then for some normal
structure, the germ group is isomorphic (`≃*`) to `Fin r → Multiplicative ℤ`,
the product of `r` copies of the integers, trivial when `r = 0`.

Source: C. Bleak and D. Lanoue, *A family of non-isomorphism results*,
*Geometriae Dedicata* 146 (2010), §§2.1–2.2 of the linked version for germs and
rational coordinates, and §3.1, Lemma 3 for the isomorphism in finite dimension,
https://arxiv.org/pdf/0807.4955v1. -/
public theorem_wanted brinThompsonGerms_isomorphic_pow_int (n : ℕ)
    (hn : 0 < n) (x : Cube n) :
    ∃ (_ : (germTrivial n x).Normal),
      Nonempty ((↥(stabilizerInter n x) ⧸ germTrivial n x) ≃*
        (Fin (numEventuallyPeriodicCoords n x) → Multiplicative ℤ))

end WantedExt.Geometry.BrinThompsonGermsWanted
