/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.Data.Rat.Cast.Order

/-!
# Integrality of elementary symmetric expansions

The elementary symmetric generators in `n` variables give polynomial coordinates over both
`ℤ` and `ℚ`. Comparing these coordinates recovers integral coefficients from a rational
partition-indexed expansion of an integer polynomial.
-/

namespace MvPolynomial

variable {n : ℕ}

private noncomputable def partMultiplicity (p : Nat.Partition n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => p.parts.count (i.val + 1)

private theorem partMultiplicity_injective : Function.Injective (partMultiplicity (n := n)) := by
  intro p q h
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro k
  by_cases hk : 0 < k ∧ k ≤ n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1.ne'
    exact DFunLike.congr_fun h ⟨j, by omega⟩
  · have outside (s : Nat.Partition n) : k ∉ s.parts := fun hm =>
      hk ⟨s.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
    simp [Multiset.count_eq_zero_of_notMem, outside]

private theorem prod_by_partMultiplicity {M : Type*} [CommMonoid M] (p : Nat.Partition n)
    (f : ℕ → M) : (p.parts.map f).prod = ∏ i : Fin n, f (i.val + 1) ^ partMultiplicity p i := by
  classical
  let idx (i : Fin n) := i.val + 1
  have hs : p.parts.toFinset ⊆ Finset.univ.image idx := by
    intro k hk
    have hm := Multiset.mem_toFinset.mp hk
    have hpos := p.parts_pos hm
    have hle := Nat.Partition.le_of_mem_parts hm
    exact Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp [idx]; omega⟩
  rw [Finset.prod_multiset_map_count]
  change _ = ∏ i : Fin n, f (idx i) ^ p.parts.count (idx i)
  rw [← Finset.prod_image (f := fun k => f k ^ p.parts.count k)
    (show Set.InjOn idx _ from fun a _ b _ h => Fin.ext (Nat.add_right_cancel h))]
  exact Finset.prod_subset hs fun k _ hk => by
    rw [Multiset.count_eq_zero_of_notMem (fun h => hk (Multiset.mem_toFinset.mpr h)), pow_zero]

private noncomputable def elementaryCoordinates {R : Type*} [CommSemiring R]
    (a : Nat.Partition n → R) : MvPolynomial (Fin n) R :=
  ∑ p, monomial (partMultiplicity p) (a p)

private theorem eval_elementaryCoordinates {R : Type*} [CommSemiring R] (a : Nat.Partition n → R) :
    (esymmAlgHom (Fin n) R n (elementaryCoordinates a)).val =
      ∑ p, C (a p) * (p.parts.map (esymm (Fin n) R)).prod := by
  rw [esymmAlgHom_apply]
  simp only [elementaryCoordinates, map_sum, aeval_monomial, algebraMap_eq, Finsupp.prod_pow,
    prod_by_partMultiplicity]

private theorem map_esymm_coordinates {R S : Type*} [CommSemiring R] [CommSemiring S]
    (g : R →+* S) (p : MvPolynomial (Fin n) R) :
    map g (esymmAlgHom (Fin n) R n p).val = (esymmAlgHom (Fin n) S n (map g p)).val := by
  simp only [esymmAlgHom_apply]
  induction p using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, map_esymm]

private theorem lift_elementaryCoordinates {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : Function.Injective g) {f : MvPolynomial (Fin n) R}
    {q : MvPolynomial (Fin n) S} (h : map g f = (esymmAlgHom (Fin n) S n q).val) :
    ∃ p : MvPolynomial (Fin n) R, map g p = q := by
  have hf : f.IsSymmetric := by
    intro e
    apply map_injective g hg
    rw [map_rename, h]
    exact (esymmAlgHom (Fin n) S n q).property e
  obtain ⟨p, hp⟩ := (esymmAlgHom_fin_bijective R n).surjective ⟨f, hf⟩
  refine ⟨p, (esymmAlgHom_fin_bijective S n).injective (Subtype.ext ?_)⟩
  rw [← map_esymm_coordinates, hp]
  exact h

private theorem coeff_elementaryCoordinates {R : Type*} [CommSemiring R] (a : Nat.Partition n → R)
    (p : Nat.Partition n) : (elementaryCoordinates a).coeff (partMultiplicity p) = a p := by
  classical
  simp [elementaryCoordinates, coeff_monomial, partMultiplicity_injective.eq_iff]

/-- If an integer polynomial in `n` variables has a nonnegative rational expansion in the
products of elementary symmetric polynomials indexed by partitions of `n`, the very same
coefficients are natural numbers, and the expansion holds over the integers. -/
public theorem exists_nat_esymm_expansion_of_rat (f : MvPolynomial (Fin n) ℤ)
    (a : Nat.Partition n → ℚ) (ha : ∀ p, 0 ≤ a p)
    (hf : map (Int.castRingHom ℚ) f = ∑ p, C (a p) * (p.parts.map (esymm (Fin n) ℚ)).prod) :
    ∃ c : Nat.Partition n → ℕ, (∀ p, (c p : ℚ) = a p) ∧
      f = ∑ p, (c p : MvPolynomial (Fin n) ℤ) * (p.parts.map (esymm (Fin n) ℤ)).prod := by
  rw [← eval_elementaryCoordinates] at hf
  obtain ⟨z, hz⟩ := lift_elementaryCoordinates (Int.castRingHom ℚ) Int.cast_injective hf
  have hzcoeff (p : Nat.Partition n) : (z.coeff (partMultiplicity p) : ℚ) = a p := by
    rw [← coeff_elementaryCoordinates a p, ← hz, coeff_map]
    rfl
  let c (p : Nat.Partition n) := (z.coeff (partMultiplicity p)).toNat
  have hc (p : Nat.Partition n) : (c p : ℚ) = a p := by
    have hpos : 0 ≤ z.coeff (partMultiplicity p) := by exact_mod_cast (hzcoeff p ▸ ha p)
    rw [← hzcoeff]
    exact_mod_cast Int.toNat_of_nonneg hpos
  refine ⟨c, hc, map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  rw [hf, eval_elementaryCoordinates]
  simp only [map_sum, map_mul, map_natCast, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_esymm, ← hc, map_natCast C]

end MvPolynomial
