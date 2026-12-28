/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.PlaneMass
public import MathlibExt.GroupTheory.ZassenhausConjecture.CharacterClasses

/-!
# Separating the endpoint planes

If the translation in each coordinate depends only on its own block index, the full block
sum is a product. Holding the other coordinate fixed leaves just a translated plane.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

private theorem const_planeTranslation {K : Type*} [Field K] [Fintype K] (x : K × K) :
    planeTranslation (fun _ ↦ x) = single (Multiplicative.ofAdd x) 1 := by
  unfold planeTranslation
  rw [← Finset.sum_mul, (complete_planeBlock K).complete, one_mul]

private theorem separate (s : Option (Option (ZMod 7)) → ZMod 7 × ZMod 7)
    (t : Option (Option (ZMod 19)) → ZMod 19 × ZMod 19) :
    blockTranslation (fun a ↦ firstPlane (.ofAdd (s a.1)) * secondPlane (.ofAdd (t a.2))) =
      mapDomainRingHom ℚ SemidirectProduct.inl
        (mapDomainRingHom ℚ firstPlane (planeTranslation s) *
          mapDomainRingHom ℚ secondPlane (planeTranslation t)) := by
  unfold blockTranslation
  congr 1
  simp only [combineBlocks, MonoidHom.coe_mk, OneHom.coe_mk, of_apply]
  rw [Fintype.sum_prod_type]
  simp only [planeTranslation, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [normalBlock, map_mul]
  have h₇ : mapDomainRingHom ℚ firstPlane (single (Multiplicative.ofAdd (s i)) 1) =
      single (firstPlane (.ofAdd (s i))) 1 := mapDomain_single
  have h₁₉ : mapDomainRingHom ℚ secondPlane (single (Multiplicative.ofAdd (t j)) 1) =
      single (secondPlane (.ofAdd (t j))) 1 := mapDomain_single
  rw [h₇, h₁₉, mul_mul_mul_comm _ (single _ _), single_mul_single, one_mul]

private theorem plane_expand {K : Type*} [Fintype K]
    (a : MonoidAlgebra ℚ (Multiplicative (K × K))) :
    a = ∑ z : K × K, single (Multiplicative.ofAdd z) (a.coeff (Multiplicative.ofAdd z)) := by
  classical
  ext g
  obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective g
  simp [coeff_sum, Finsupp.single_apply]

private theorem embed_planes (a : ZMod 7 × ZMod 7) (b : ZMod 19 × ZMod 19) :
    firstPlane (.ofAdd a) * secondPlane (.ofAdd b) =
      Multiplicative.ofAdd ((⟨a.1, a.2⟩, ⟨b.1, b.2⟩) : CoordinateRing) := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul]
  exact Prod.ext (add_zero _) (zero_add _)

/-- **First endpoint expansion.** For the first table, the full group-ring element is the
seven-plane translation sum supported on vectors $(z,1)$, with exactly its plane coefficients.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, proof of Theorem A; expansion proved here)][eisele-margolis2018zassenhaus]. -/
public theorem first_endpoint_expansion : blockTranslation firstOffset = ∑ z : ZMod 7 × ZMod 7,
    single (sevenSlice z) ((planeTranslation shiftSeven).coeff (Multiplicative.ofAdd z)) := by
  let t : ZMod 19 × ZMod 19 := (1, 0)
  have hn : firstOffset = fun a : PlaneBlockIndex ↦ firstPlane (.ofAdd (shiftSeven a.1)) *
      secondPlane (.ofAdd t) := by
    funext a
    rw [embed_planes]
    rfl
  rw [hn, separate shiftSeven (fun _ ↦ t), const_planeTranslation]
  conv_lhs => rw [plane_expand (planeTranslation shiftSeven)]
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [mapDomainRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    mapDomain_single, single_mul_single, mul_one]
  congr 1
  apply congrArg SemidirectProduct.inl
  exact embed_planes z t

/-- **Class sum of the first endpoint.** In the explicit rational torsion unit for the
seven-plane table, the sum of coefficients on the diagonal conjugacy class is $2$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Theorem A; coefficient computation for this local table)][eisele-margolis2018zassenhaus]. -/
public theorem first_endpoint_classSum :
    (mapDomain ConjClasses.mk (blockTranslation firstOffset)).coeff
      (ConjClasses.mk diagonal) = 2 := by
  have hfinite : (∑ z : ZMod 7 × ZMod 7, if (z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2) ^ 2 = 1 then
      planeNumerator shiftSeven z else 0) = 98 := by decide
  classical
  let push : MonoidAlgebra ℚ ExampleGroup →+ MonoidAlgebra ℚ (ConjClasses ExampleGroup) :=
    ⟨⟨mapDomain ConjClasses.mk, mapDomain_zero _⟩, mapDomain_add _⟩
  have hc (z : ZMod 7 × ZMod 7) : ConjClasses.mk (sevenSlice z) = ConjClasses.mk diagonal ↔
      (z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2) ^ 2 = 1 := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, diagonal_class_sevenSlice]
  have hs : 49 * (push (blockTranslation firstOffset)).coeff (ConjClasses.mk diagonal) =
      ((∑ z : ZMod 7 × ZMod 7, if (z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2) ^ 2 = 1 then
        planeNumerator shiftSeven z else 0 : ℤ) : ℚ) := by
    rw [first_endpoint_expansion, map_sum, coeff_sum, Finsupp.finsetSum_apply, Finset.mul_sum,
      Int.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [push, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mapDomain_single, coeff_single,
      Finsupp.single_apply, hc]
    split
    · have h := scaled_planeTranslation_coeff shiftSeven z
      norm_num [ZMod.card] at h
      exact h
    · simp
  rw [hfinite] at hs
  norm_num at hs
  change (push (blockTranslation firstOffset)).coeff (ConjClasses.mk diagonal) = 2
  linarith only [hs]

/-- **Nineteen-plane diagonal slice.** A point $z=(x,y)$ in the second plane gives the
normal-subgroup element $(1,x+yY)$ of $G$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, proof of Theorem A)][eisele-margolis2018zassenhaus]. -/
@[expose] public def nineteenSlice (z : ZMod 19 × ZMod 19) : ExampleGroup :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1, ⟨z.1, z.2⟩))

/-- **Second endpoint expansion.** The second full group-ring element is the nineteen-plane
translation sum on the slice $(1,z)$, with its original plane coefficients.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, proof of Theorem A; expansion proved here)][eisele-margolis2018zassenhaus]. -/
public theorem second_endpoint_expansion : blockTranslation secondOffset = ∑ z : ZMod 19 × ZMod 19,
    single (nineteenSlice z) ((planeTranslation shiftNineteen).coeff (Multiplicative.ofAdd z)) := by
  let s : ZMod 7 × ZMod 7 := (1, 0)
  have hn : secondOffset = fun a : PlaneBlockIndex ↦ firstPlane (.ofAdd s) *
      secondPlane (.ofAdd (shiftNineteen a.2)) := by
    funext a
    rw [embed_planes]
    rfl
  rw [hn, separate (fun _ ↦ s) shiftNineteen, const_planeTranslation]
  conv_lhs => rw [plane_expand (planeTranslation shiftNineteen)]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [mapDomainRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    mapDomain_single, single_mul_single, one_mul]
  congr 1
  apply congrArg SemidirectProduct.inl
  exact embed_planes s z

private theorem clear_sum {I G : Type*} [Fintype I] (f : I → G) (c : I → ℚ) (m : ℚ)
    (z : I → ℤ) (h : ∀ i, m * c i = z i) (g : G) :
    ∃ n : ℤ, m * (∑ i, single (f i) (c i)).coeff g = n := by
  classical
  refine ⟨∑ i, if f i = g then z i else 0, ?_⟩
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply,
    Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact h i
  · simp

/-- **Endpoint denominators.** Multiplication by $7^2$ clears all coefficients of the first
endpoint, and multiplication by $19^2$ clears those of the second, in the full rational group
algebra. Consequently these endpoints are defined over the two respective principal localizations.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, Proposition 7.11; table denominators proved here)][eisele-margolis2018zassenhaus]. -/
public theorem endpoint_denominators :
    (∀ g, ∃ z : ℤ, (7 : ℚ) ^ 2 * (blockTranslation firstOffset).coeff g = z) ∧
    (∀ g, ∃ z : ℤ, (19 : ℚ) ^ 2 * (blockTranslation secondOffset).coeff g = z) := by
  rw [first_endpoint_expansion, second_endpoint_expansion]
  refine ⟨clear_sum _ _ _ (planeNumerator shiftSeven) ?_,
    clear_sum _ _ _ (planeNumerator shiftNineteen) ?_⟩ <;> intro _
  · simpa [ZMod.card] using scaled_planeTranslation_coeff shiftSeven _
  · simpa [ZMod.card] using scaled_planeTranslation_coeff shiftNineteen _

end MathlibExt.GroupTheory.ZassenhausConjecture
