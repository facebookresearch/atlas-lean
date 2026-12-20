/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.SelfAdjointProjections
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open LinearMap

/-- Consumer over `ℂ`, the case used for averaging projections of a finite group. -/
private theorem exactSource {V ι : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hB : ∀ x, B x x = 0 → x = 0)
    (s : Finset ι) {p q : ι → Module.End ℂ V}
    (hp : ∀ i, IsIdempotentElem (p i)) (hq : ∀ i, IsIdempotentElem (q i))
    (hpB : ∀ i, IsAdjointPair B B (p i) (p i)) (hqB : ∀ i, IsAdjointPair B B (q i) (q i))
    (hpp : ∀ i j, Commute (p i) (p j)) (hqq : ∀ i j, Commute (q i) (q j))
    (hpq : ∀ i j, i ≠ j → Commute (p i) (q j)) :
    (⨅ i ∈ s, range (p i)) ⊓ (⨆ i ∈ s, range (q i)) ≤
      ⨆ i ∈ s, (range (q i) ⊓ ⨅ j ∈ s, range (p j)) :=
  iInf_range_inf_iSup_range_le_of_anisotropic_of_isIdempotentElem_of_isAdjointPair_of_commute
    hB s hp hq hpB hqB hpp hqq hpq

/-- One index: the statement reduces to `range p ⊓ range q ≤ range q ⊓ range p`, and the
cross-index hypothesis is vacuous. -/
example {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : V →ₗ[K] V →ₗ⋆[K] K} (hB : ∀ x, B x x = 0 → x = 0)
    {p q : Module.End K V} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpB : IsAdjointPair B B p p) (hqB : IsAdjointPair B B q q) (hqq : Commute q q) :
    (⨅ i ∈ ({()} : Finset Unit), range p) ⊓ (⨆ i ∈ ({()} : Finset Unit), range q) ≤
      ⨆ i ∈ ({()} : Finset Unit), (range q ⊓ ⨅ j ∈ ({()} : Finset Unit), range p) :=
  iInf_range_inf_iSup_range_le_of_anisotropic_of_isIdempotentElem_of_isAdjointPair_of_commute
    (p := fun _ => p) (q := fun _ => q) hB {()}
    (fun _ => hp) (fun _ => hq) (fun _ => hpB) (fun _ => hqB) (fun _ _ => Commute.refl p)
    (fun _ _ => hqq) (fun i j h => absurd (Subsingleton.elim i j) h)
