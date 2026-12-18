/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The `q`-th power map of a finite extension of `𝔽_q`

For a finite field `K` with `q` elements and a finite extension `L` of `K`, the map `t ↦ t ^ q` is
a field automorphism of `L`, Mathlib's `FiniteField.frobeniusAlgEquivOfAlgebraic`, and its fixed
points are exactly the elements of `K`: they are roots of `X ^ q - X`, which has at most `q` roots,
and the `q` elements of `K` are already roots.

Source: Keith Conrad, *Finite fields*, expository notes, Section 5.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-- **The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$.** Let
$\mathbb{F}_q$ be a finite field with $q$ elements and let $F$ be a finite extension field of
$\mathbb{F}_q$. Then the map $F \to F$, $t \mapsto t^q$, is an automorphism of the field $F$, and
the set of elements of $F$ that it fixes is exactly $\mathbb{F}_q$.

Source: Keith Conrad, *Finite fields*, expository notes,
<https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf>, Section 5, opening
paragraph, p. 10. -/
public theorem pow_card_ringEquiv_and_fixed_iff (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    (∃ σ : L ≃+* L, ∀ t, σ t = t ^ Fintype.card K) ∧
      ∀ t : L, t ^ Fintype.card K = t ↔ t ∈ Set.range (algebraMap K L) := by
  classical
  refine ⟨⟨(FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv, fun t => ?_⟩,
    fun t => ⟨fun ht => ?_, ?_⟩⟩
  · change FiniteField.frobeniusAlgEquivOfAlgebraic K L t = _
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  · -- `X ^ q - X` has at most `q` roots, and `K` already supplies `q` of them.
    by_contra hnot
    set q := Fintype.card K with hq
    have hq1 : 1 < q := Fintype.one_lt_card
    let Z : Finset L := insert t (Finset.univ.image (algebraMap K L))
    have hZ : Z.card = q + 1 := by
      rw [Finset.card_insert_of_notMem (by simpa using hnot),
        Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
    have hroots : Z.val ⊆ (X ^ q - X : L[X]).roots := by
      intro x hx
      rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq1), Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ht
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        rw [← map_pow, FiniteField.pow_card]
    have hle := Polynomial.card_le_degree_of_subset_roots hroots
    rw [Polynomial.natDegree_X_pow_sub_X hq1, hZ] at hle
    omega
  · rintro ⟨k, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

end

end MetaMathlibExt
