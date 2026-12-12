/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import Mathlib.NumberTheory.LSeries.PrimesInAP
import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen

/-!
# Locally integer polynomial functions on cofinite sets of primes

A function that is locally integer polynomial on a cofinite neighborhood of every point
of a cofinite subset of positive primes is locally integer polynomial on that subset.
Dirichlet's theorem supplies infinitely many common prime nodes in the progressions needed
by the two-set gluing theorem.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
  Article A41, Corollary 5.
-/

namespace MetaMathlibExt

private theorem cofinite_primes_inter_progression (A B : Set ℤ)
    (hA : ({p : ℤ | Prime p ∧ 0 < p} \ A).Finite)
    (hB : ({p : ℤ | Prime p ∧ 0 < p} \ B).Finite)
    (a b : ℤ) (ha : Prime a ∧ 0 < a) (hb : Prime b ∧ 0 < b) (hab : a ≠ b) :
    (A ∩ B ∩ {w | ∃ m : ℤ, w = a + (b - a) * m}).Infinite := by
  have hcop : IsCoprime a b := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply (Nat.coprime_primes (Int.prime_iff_natAbs_prime.mp ha.1)
      (Int.prime_iff_natAbs_prime.mp hb.1)).mpr
    intro h
    apply hab
    simpa only [Int.natCast_natAbs, abs_of_pos ha.2, abs_of_pos hb.2] using
      congrArg (fun n : ℕ ↦ (n : ℤ)) h
  have hdiff : IsCoprime a (b - a) := by
    simpa only [one_mul] using
      (IsCoprime.sub_mul_right_right_iff (x := a) (y := b) (z := 1)).mpr hcop
  let : NeZero (b - a).natAbs := ⟨by
    intro h
    apply sub_ne_zero.mpr hab.symm
    exact Int.natAbs_eq_zero.mp h⟩
  have hunit : IsUnit (a : ZMod (b - a).natAbs) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using
      (Int.isCoprime_iff_nat_coprime.mp hdiff).symm
  have hinf : ({p : ℤ | Prime p ∧ 0 < p} ∩
      {w | ∃ m : ℤ, w = a + (b - a) * m}).Infinite := by
    refine ((Nat.infinite_setOfPred_prime_and_eq_mod hunit).image
      (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).injOn).mono ?_
    rintro _ ⟨p, ⟨hp, hpa⟩, rfl⟩
    refine ⟨⟨Nat.prime_iff_prime_int.mp hp, by exact_mod_cast hp.pos⟩, ?_⟩
    have hmod : (p : ℤ) ≡ a [ZMOD ((b - a).natAbs : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff (p : ℤ) a (b - a).natAbs).mp (by simpa using hpa)
    obtain ⟨m, hm⟩ := Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp hmod.symm)
    exact ⟨m, by linarith⟩
  refine (hinf.sdiff (hA.union hB)).mono ?_
  rintro w ⟨⟨hwP, hw⟩, hmiss⟩
  exact ⟨⟨by_contra fun h ↦ hmiss (Or.inl ⟨hwP, h⟩),
    by_contra fun h ↦ hmiss (Or.inr ⟨hwP, h⟩)⟩, hw⟩

@[expose] public section

/-- **Locally integer polynomial functions on cofinite sets of primes.** Let $P$ be the set of
positive prime numbers in $\mathbb{Z}$, let $U \subseteq P$ with $P \setminus U$ finite, let
$f : \mathbb{Z} \to \mathbb{Z}$, and for $S \subseteq \mathbb{Z}$ write $\mathrm{LIP}(S)$ for the
ring of locally integer polynomial (LIP) functions $S \to \mathbb{Z}$. Then the restriction of
$f$ to $U$ lies in $\mathrm{LIP}(U)$ if and only if every $a \in U$ lies in some $W \subseteq U$
with $P \setminus W$ finite such that the restriction of $f$ to $W$ lies in $\mathrm{LIP}(W)$.

In the cofinite topology on $P$ the nonempty open sets are the subsets with finite complement,
so this says that a function which is LIP on an open neighbourhood of each point of a nonempty
open set $U$ is LIP on $U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 5 (`integers-2025-A41-cor-5`). -/
public theorem lip_sheaf_cofinite_primes (U : Set ℤ) (hUS : U ⊆ {p | Prime p ∧ 0 < p})
    (hU : ({p : ℤ | Prime p ∧ 0 < p} \ U).Finite) (f : ℤ → ℤ) :
    (∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧ ({p : ℤ | Prime p ∧ 0 < p} \ W).Finite ∧
      W.domRestrict f ∈ lipSubring W) ↔ U.domRestrict f ∈ lipSubring U
    := by
  constructor
  · intro hlocal
    classical
    apply mem_lipSubring_iff.mpr
    intro S
    obtain rfl | ⟨s, _⟩ := S.eq_empty_or_nonempty
    · exact ⟨0, by simp⟩
    obtain ⟨A, hAU, _, hA, hfA⟩ := hlocal s s.property
    have cover (T : Finset U) : ∃ V : Set ℤ, V ⊆ U ∧
        ({p : ℤ | Prime p ∧ 0 < p} \ V).Finite ∧
        V.domRestrict f ∈ lipSubring V ∧ ∀ t ∈ T, (t : ℤ) ∈ V := by
      induction T using Finset.induction_on with
      | empty => exact ⟨A, hAU, hA, hfA, by simp⟩
      | @insert b T _ ih =>
        obtain ⟨V, hVU, hV, hfV, hT⟩ := ih
        obtain ⟨B, hBU, hb, hB, hfB⟩ := hlocal b b.property
        refine ⟨V ∪ B, Set.union_subset hVU hBU,
          hV.subset (by intro p hp; exact ⟨hp.1, fun h ↦ hp.2 (Or.inl h)⟩),
          lip_union_of_infinite_progression_intersections f hfV hfB ?_, ?_⟩
        · intro x hx y hy hxy
          exact cofinite_primes_inter_progression V B hV hB x y
            (hUS (hVU hx)) (hUS (hBU hy)) hxy
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact Or.inr hb
          · exact Or.inl (hT t ht)
    obtain ⟨V, _, _, hfV, hSV⟩ := cover S
    let lift (t : S) : V := ⟨(t.val : ℤ), hSV t.val t.property⟩
    obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hfV (S.attach.image lift)
    exact ⟨p, fun t ht ↦ hp (lift ⟨t, ht⟩)
      (Finset.mem_image_of_mem _ (S.mem_attach _))⟩
  · intro hf a ha
    exact ⟨U, Set.Subset.rfl, ha, hU, hf⟩

end

end MetaMathlibExt
