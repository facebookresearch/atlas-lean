/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# A nonabelian group of order `p³` has `p² + p - 1` conjugacy classes

Let `p` be a prime and `G` a nonabelian group of order `p³`. Then `G` has `p² + p - 1`
conjugacy classes: `p` of them have one element and the other `p² - 1` have `p` elements.

The center of `G` has order `p`: it is nontrivial, it is not all of `G`, and it cannot have index
`p`, since a group with cyclic quotient by its center is abelian. For a noncentral `g`, the
centralizer of `g` contains the center and `g`, and is proper, so it has order `p²` and the class
of `g` has `p` elements. The class equation then counts `(p³ - p) / p = p² - 1` nontrivial
classes, and the one-element classes are the `p` central elements.

## Main results

* `IsPGroup.card_conjClasses_of_card_eq_prime_pow_three`

## References

* K. Conrad, *Groups of order p³*, Remark 3.3, pp. 4–5,
  https://kconrad.math.uconn.edu/blurbs/grouptheory/groupsp3.pdf.
-/

@[expose] public section

open Subgroup ConjClasses

namespace IsPGroup

set_option backward.isDefEq.respectTransparency false in
/-- **A nonabelian group of order `p³` has `p² + p - 1` conjugacy classes.** Let `p` be a prime
and `G` a nonabelian group of order `p³`. Then `G` has `p² + p - 1` conjugacy classes; the
one-element classes (those outside `ConjClasses.noncenter G`) number `p`, the others number
`p² - 1`, and each of the others has `p` elements.

Source: K. Conrad, *Groups of order p³*, Remark 3.3, pp. 4–5,
https://kconrad.math.uconn.edu/blurbs/grouptheory/groupsp3.pdf; the proof is derived here. -/
theorem card_conjClasses_of_card_eq_prime_pow_three {G : Type*} [Group G] {p : ℕ}
    [hp : Fact p.Prime] (hG : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    Nat.card (ConjClasses G) = p ^ 2 + p - 1 ∧ (noncenter G)ᶜ.ncard = p ∧
      (noncenter G).ncard = p ^ 2 - 1 ∧ ∀ c ∈ noncenter G, Nat.card c.carrier = p := by
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero 3 hp.out.ne_zero)
  have hpG : IsPGroup p G := IsPGroup.of_card hG
  have hp1 : 1 < p := hp.out.one_lt
  -- the center has order `p`
  have hZ : Nat.card (center G) = p := by
    obtain ⟨k, hk0, hk⟩ := card_center_eq_prime_pow hG (by norm_num)
    have hdvd : p ^ k ∣ p ^ 3 := hk ▸ hG ▸ card_subgroup_dvd_card _
    have hk3 : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp1).mp hdvd
    interval_cases k
    · simpa using hk
    · exfalso
      have hidx : (center G).index = p := by
        have h := (center G).card_mul_index
        rw [hk, hG] at h
        have : p ^ 2 * (center G).index = p ^ 2 * p := by rw [h]; ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      have hq : Nat.card (G ⧸ center G) = p := hidx
      have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card hq
      exact hnc ((QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rw [QuotientGroup.ker_mk']))
    · exfalso
      have htop : center G = ⊤ := eq_top_of_card_eq _ (by rw [hk, hG])
      exact hnc (center_eq_top_iff.mp htop)
  -- noncentral classes have `p` elements
  have hclass : ∀ c ∈ noncenter G, Nat.card c.carrier = p := by
    intro c hc
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    have hgZ : g ∉ center G := fun h => ((mk_bijOn G).mapsTo h) hc
    set C := centralizer ({g} : Set G) with hCdef
    have hZC : center G ≤ C := center_le_centralizer _
    have hgC : g ∈ C := mem_centralizer_singleton_iff.mpr rfl
    have hCtop : C ≠ ⊤ := by
      intro h
      apply hgZ
      rw [mem_center_iff]
      intro x
      have hx : x ∈ C := h ▸ mem_top x
      exact (mem_centralizer_singleton_iff.mp hx)
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hpG.to_subgroup C)
    have hCdvd : p ^ m ∣ p ^ 3 := hm ▸ hG ▸ card_subgroup_dvd_card C
    have hm3 : m ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp1).mp hCdvd
    have hZdvd : p ∣ p ^ m := by
      have h := card_dvd_of_le hZC
      rwa [hZ, hm] at h
    have hm1 : m ≠ 1 := by
      rintro rfl
      have hle : Nat.card C ≤ Nat.card (center G) := by rw [hm, hZ, pow_one]
      exact hgZ (eq_of_le_of_card_ge hZC hle ▸ hgC)
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact absurd (Nat.le_of_dvd one_pos (by simpa using hZdvd)) (by omega)
    have hm3' : m ≠ 3 := by
      rintro rfl
      exact hCtop (eq_top_of_card_eq _ (by rw [hm, hG]))
    have hm2 : m = 2 := by omega
    have hidx : C.index = p := by
      have h := C.card_mul_index
      rw [hm, hm2, hG] at h
      have : p ^ 2 * C.index = p ^ 2 * p := by rw [h]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    rw [← ConjAct.orbit_eq_carrier_conjClasses, Nat.card_coe_set_eq,
      ← MulAction.index_stabilizer, ← hidx, hCdef, centralizer_eq_comap_stabilizer,
      index_comap_of_surjective _ (ConjAct.toConjAct (G := G)).surjective]
  -- the class equation
  have hceq := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  have hsum : ∑ᶠ x ∈ noncenter G, Nat.card x.carrier = ∑ᶠ x ∈ noncenter G, p :=
    finsum_mem_congr rfl hclass
  rw [hsum, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hZ, hG, smul_eq_mul] at hceq
  have hnon : (noncenter G).ncard = p ^ 2 - 1 := by
    have h : ((noncenter G).ncard + 1) * p = p ^ 2 * p := by
      rw [add_mul, one_mul, add_comm, hceq]
      ring
    have := Nat.eq_of_mul_eq_mul_right (by omega) h
    omega
  have hcompl : (noncenter G)ᶜ.ncard = p := by
    rw [← (mk_bijOn G).ncard_eq, ← Nat.card_coe_set_eq]
    exact hZ
  refine ⟨?_, hcompl, hnon, hclass⟩
  rw [← Set.ncard_add_ncard_compl (noncenter G), hnon, hcompl]
  have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

end IsPGroup
