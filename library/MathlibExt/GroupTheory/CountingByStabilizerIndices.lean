/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Counting a finite set by the indices of its point stabilizers

This module proves that if a group `G` acts on a finite type `X` and `x : Fin m → X` picks one
representative from each orbit, then `Fintype.card X = ∑ i : Fin m, (stabilizer G (x i)).index`.

## Main statements

* `MathlibExt.GroupTheory.CountingByStabilizerIndicesWanted.card_eq_sum_index_stabilizer`:
  the cardinality of a finite `G`-set equals the sum of the indices of the stabilizers of a
  complete set of orbit representatives.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CountingByStabilizerIndicesWanted

/-- **Counting a finite set by the indices of its point stabilizers.** Let a group `G` act on a
finite set `X`, and choose points `x i`, indexed by `Fin m`, whose orbit classes give a bijection
with all orbits. Then `|X| = ∑ i, [G : G_{x i}]`.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 4, Corollary 4.8, p. 61, and
Proposition 4.11, equation (20), p. 62, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem card_eq_sum_index_stabilizer (G X : Type*) [Group G] [MulAction G X]
    [Fintype X] (m : ℕ) (x : Fin m → X)
    (hx : Function.Bijective
      (fun i : Fin m => (Quotient.mk'' (x i) : MulAction.orbitRel.Quotient G X))) :
    Fintype.card X = ∑ i : Fin m, (MulAction.stabilizer G (x i)).index := by
  classical
  let e : Fin m ≃ MulAction.orbitRel.Quotient G X := Equiv.ofBijective _ hx
  let φ : MulAction.orbitRel.Quotient G X → X := fun ω => x (e.symm ω)
  have hφ : ∀ ω : MulAction.orbitRel.Quotient G X, Quotient.mk'' (φ ω) = ω := fun ω =>
    e.apply_symm_apply ω
  have e_sig : X ≃ Σ i : Fin m, G ⧸ MulAction.stabilizer G (x i) :=
    (MulAction.selfEquivSigmaOrbitsQuotientStabilizer' G X hφ).trans <|
      (Equiv.sigmaCongrLeft e).symm.trans <|
        Equiv.sigmaCongrRight fun i =>
          Equiv.cast (congrArg (fun y => G ⧸ MulAction.stabilizer G y)
            (congrArg x (e.symm_apply_apply i)))
  have hfin : ∀ i : Fin m, Finite (G ⧸ MulAction.stabilizer G (x i)) := fun i =>
    Finite.of_injective (fun q => e_sig.symm ⟨i, q⟩) fun _ _ h =>
      eq_of_heq (Sigma.mk.inj_iff.mp (e_sig.symm.injective h)).2
  let _ : ∀ i : Fin m, Fintype (G ⧸ MulAction.stabilizer G (x i)) := fun i =>
    @Fintype.ofFinite _ (hfin i)
  rw [Fintype.card_congr e_sig, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end MathlibExt.GroupTheory.CountingByStabilizerIndicesWanted
