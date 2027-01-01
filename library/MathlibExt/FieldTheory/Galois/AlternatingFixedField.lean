/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import MathlibExt.FieldTheory.Galois.RootDifferences

/-!
# The fixed field of the even Galois permutations

`MathlibExt.FieldTheory.fixedField_comap_alternatingGroup` describes this field and gives the
square-discriminant criterion for the Galois group to act by even permutations.
-/

public section

open Polynomial IntermediateField

namespace MathlibExt.FieldTheory

/-- **The discriminant detects even Galois permutations.** Let $f$ be a monic separable polynomial
of degree $n$ over a field $F$ of characteristic different from two, and let $S$ be a splitting
field of $f$ over $F$. Order the roots in $S$ as $r_0,\dots,r_{n-1}$ and put
$v = \prod_{i < j}(r_i-r_j)$ and $D = v^2$. Let $G$ be the Galois group of $S/F$ acting on these
roots. The subgroup $G \cap A_n$ of automorphisms inducing even permutations has fixed field
$F(v)$. Moreover, $G \subseteq A_n$ if and only if $v \in F$, and $v \in F$ if and only if
$D$ is the square of an element of $F$.

Source: [J. S. Milne, *Fields and Galois Theory* (Corollary 4.2(a)–(b), pp. 47–48,
monic normalization on p. 47)][milne2022fields] (not read; unverified). -/
theorem fixedField_comap_alternatingGroup {F S : Type*} [Field F] [Field S] [Algebra F S]
    [NeZero (2 : F)] {f : F[X]} (hm : f.Monic) (hs : f.Separable) [f.IsSplittingField F S]
    (r : Fin f.natDegree ≃ f.rootSet S) :
    let _ : Fact (f.map (algebraMap F S)).Splits := ⟨IsSplittingField.splits S f⟩
    let ρ := r.symm.permCongrHom.toMonoidHom.comp
      ((Gal.galActionHom f S).comp (Gal.restrict f S))
    let x : Fin f.natDegree → S := Subtype.val ∘ r
    let v := ∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)
    let A := alternatingGroup (Fin f.natDegree)
    fixedField (A.comap ρ) = F⟮v⟯ ∧
      (ρ.range ≤ A ↔ v ∈ Set.range (algebraMap F S)) ∧
      (v ∈ Set.range (algebraMap F S) ↔ ∃ a : F, algebraMap F S (a ^ 2) = v ^ 2) := by
  intro hsplit ρ x v A
  have := IsSplittingField.finiteDimensional S f
  have : IsGalois F S := IsGalois.of_separable_splitting_field hs
  have hx : Function.Injective x := Subtype.val_injective.comp r.injective
  have hroots : Set.range x = f.rootSet S := by simp [x, Set.range_comp]
  have hv : v ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)
  have htwo : (2 : S) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap F S) (algebraMap F S).injective).mpr
      (two_ne_zero (α := F))
  have heven (σ : Gal(S/F)) : ρ σ ∈ A ↔ σ v = v := by
    have hπ (i) : σ (x i) = x (ρ σ i) := by
      change σ (r i : S) = (r (r.symm (Gal.galActionHom f S (Gal.restrict f S σ) (r i))) : S)
      rw [Equiv.apply_symm_apply, Gal.galActionHom_restrict]
    have hσ : σ v = Equiv.Perm.sign (ρ σ) • v :=
      (algEquiv_prod_sub_eq_sign_smul hm hs x hx hroots σ (ρ σ) hπ).1
    rw [Equiv.Perm.mem_alternatingGroup, hσ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (ρ σ)) with h | h
    · simp [h]
    · have hneg : -v ≠ v := fun h' => mul_ne_zero htwo hv (by
        rw [two_mul]
        exact neg_eq_iff_add_eq_zero.mp h')
      simp [h, Units.neg_smul, hneg]
  refine ⟨IsGalois.fixedField_eq_iff_fixingSubgroup_eq.mpr (le_antisymm ?_ ?_), ?_, ?_⟩
  · intro σ hσ
    exact (heven σ).mpr ((mem_fixingSubgroup_iff _ σ).mp hσ v (mem_adjoin_simple_self F v))
  · rw [← le_fixedField_iff_le_fixingSubgroup, adjoin_simple_le_iff, mem_fixedField_iff]
    exact fun σ hσ => (heven σ).mp hσ
  · rw [IsGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · exact fun h σ => (heven σ).mp (h ⟨σ, rfl⟩)
    · rintro h _ ⟨σ, rfl⟩
      exact (heven σ).mpr (h σ)
  · constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [map_pow, ha]⟩
    · rintro ⟨a, ha⟩
      rw [map_pow] at ha
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha.symm with h | h
      · exact ⟨a, h.symm⟩
      · exact ⟨-a, by rw [map_neg, ← h]⟩

end MathlibExt.FieldTheory
