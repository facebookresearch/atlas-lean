/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BreuillardGreenTaoSmallDoubling
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for the Breuillard–Green–Tao theorem

The theorem is used to derive a corollary for torsion-free groups, where the normal subgroup is
trivial. The corollary is applied to the progressions `{0, ..., n}` in the integers, and the theorem
is applied to subsets of the dihedral groups which are not subgroups, in each case with one constant
for the whole family.
-/

namespace MathlibExtTest.GroupTheory.BreuillardGreenTaoSmallDoubling

open scoped Combinatorics.Additive Pointwise

/-- A bound for the size of the product set bounds the doubling constant. -/
private lemma doubling_le {G : Type*} [Group G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    {K : ℕ} (h : (A * A).card ≤ K * A.card) : ((σₘ[A] : ℚ≥0) : ℝ) ≤ K := by
  have h1 : ((σₘ[A] : ℚ≥0) : ℝ) * A.card = (A * A).card := by
    exact_mod_cast Finset.mulConst_mul_card A A
  have h2 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  refine le_of_mul_le_mul_right ?_ h2
  rw [h1]
  exact_mod_cast h

/-- A set covered by `C` left cosets of a finite subgroup `N` has at most `C * |N|` elements. -/
private lemma card_le_of_cover {G : Type*} [Group G] {A : Finset G} {N : Subgroup G} [Finite N]
    {C : ℕ} {a : Fin C → G} (h : (A : Set G) ⊆ ⋃ i, a i • (N : Set G)) :
    A.card ≤ C * Nat.card N := by
  have h1 : ∀ x : A, ∃ p : Fin C × N, a p.1 * p.2 = x := fun x => by
    obtain ⟨i, y, hy, h⟩ := Set.mem_iUnion.1 (h x.2)
    exact ⟨(i, ⟨y, hy⟩), h⟩
  choose f hf using h1
  have h2 := Nat.card_le_card_of_injective f fun x y hxy =>
    Subtype.ext (by rw [← hf x, ← hf y, hxy])
  simpa [Nat.card_prod] using h2

/-- In a torsion-free group the normal subgroup `D` is trivial, being contained in a finite set. So
a set of small doubling is covered by boundedly many left cosets of a finitely generated nilpotent
subgroup of bounded class. -/
private lemma torsionFree_corollary (K : ℝ) : ∃ C : ℕ, ∀ {G : Type} [Group G]
    [IsMulTorsionFree G] [DecidableEq G] (A : Finset G), A.Nonempty →
      ((σₘ[A] : ℚ≥0) : ℝ) ≤ K → ∃ N : Subgroup G, Group.IsNilpotent N ∧
        Group.nilpotencyClass N ≤ C ∧ Group.FG N ∧
          ∃ a : Fin C → G, (A : Set G) ⊆ ⋃ i, a i • (N : Set G) := by
  obtain ⟨C, -, H⟩ := MetaMathlibExt.breuillard_green_tao_small_doubling (K := K)
  refine ⟨C, fun {G} _ _ _ A hA hK => ?_⟩
  obtain ⟨N, D, hD, S, h1, -, h3, h4, a, ha⟩ := H A hA hK
  have hfin : (((A : Set G) / A) ^ 4).Finite := by
    have := ((A / A) ^ 4).finite_toSet
    rwa [Finset.coe_pow, Finset.coe_div] at this
  have hDfin : Finite D :=
    (Set.Finite.of_finite_image (hfin.subset h4) Subtype.val_injective.injOn).to_subtype
  obtain rfl : D = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall D).2 fun x hx => ?_
    have h5 : x ^ Nat.card D = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : D)))
    exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (Nat.card_pos (α := D)).ne'
      (Commute.one_right x) (by simpa using h5)
  have hN : Group.IsNilpotent (N ⧸ (⊥ : Subgroup N)) := ⟨C, h1⟩
  have hFG : Group.FG (N ⧸ (⊥ : Subgroup N)) := Group.fg_iff.2 ⟨S, h3, S.finite_toSet⟩
  have hs : Function.Surjective (QuotientGroup.quotientBot (G := N)).toMonoidHom :=
    (QuotientGroup.quotientBot (G := N)).surjective
  exact ⟨N, Group.nilpotent_of_surjective _ hs, (Group.nilpotencyClass_le_of_surjective _ hs).trans
    (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 h1), Group.fg_of_surjective hs,
    a, ha⟩

-- The progressions `{0, ..., n}` have doubling at most `2`. One constant `C` serves all of them, so
-- the subgroup is not trivial as soon as `n ≥ C`.
example : ∃ C : ℕ, ∀ n ≥ C, ∃ N : Subgroup (Multiplicative ℤ), N ≠ ⊥ ∧
    ∃ a : Fin C → Multiplicative ℤ, ∀ k ≤ n,
      Multiplicative.ofAdd (k : ℤ) ∈ ⋃ i, a i • (N : Set (Multiplicative ℤ)) := by
  classical
  obtain ⟨C, H⟩ := torsionFree_corollary (2 : ℕ)
  refine ⟨C, fun n hn => ?_⟩
  let f : ℕ → Multiplicative ℤ := fun k => Multiplicative.ofAdd (k : ℤ)
  have hf : Function.Injective f := fun x y h => by simpa [f] using h
  have hcard : ((Finset.range (n + 1)).image f).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  have hmul : (Finset.range (n + 1)).image f * (Finset.range (n + 1)).image f ⊆
      (Finset.range (2 * n + 1)).image f := by
    refine Finset.mul_subset_iff.2 fun x hx y hy => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_range] at hi hj
    exact Finset.mem_image.2 ⟨i + j, Finset.mem_range.2 (by omega), by simp [f, ofAdd_add]⟩
  obtain ⟨N, -, -, -, a, ha⟩ := H ((Finset.range (n + 1)).image f) (by simp) (doubling_le (by simp)
    (by
      have h1 := (Finset.card_le_card hmul).trans Finset.card_image_le
      rw [Finset.card_range] at h1
      rw [hcard]
      omega))
  refine ⟨N, ?_, a, fun k hk => ha ?_⟩
  · rintro rfl
    have h1 := card_le_of_cover ha
    rw [hcard, Subgroup.card_bot] at h1
    omega
  · exact Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega)))

-- The rotations together with one reflection form a subset of doubling at most `2` of the dihedral
-- group, which is not a subgroup for `n ≥ 2`. The subgroup `N` has index at most `2 * C`, uniformly
-- in the nonabelian groups of the family.
example : ∃ C : ℕ, ∀ n : ℕ, ∀ [NeZero n], ∃ (N : Subgroup (DihedralGroup n)) (D : Subgroup N)
    (_ : D.Normal), Subgroup.upperCentralSeries (N ⧸ D) C = ⊤ ∧
      Nat.card (DihedralGroup n) ≤ 2 * C * Nat.card N := by
  classical
  obtain ⟨C, -, H⟩ := MetaMathlibExt.breuillard_green_tao_small_doubling (K := (2 : ℕ))
  refine ⟨C, fun n _ => ?_⟩
  set A : Finset (DihedralGroup n) :=
    insert (DihedralGroup.sr 0) (Finset.univ.image DihedralGroup.r) with hA
  have hcard : A.card = n + 1 := by
    rw [hA, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
      (fun x y h => by simpa using h), Finset.card_univ, ZMod.card]
  have hAne : A.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨N, D, hD, -, h1, -, -, -, a, ha⟩ := H A hAne (doubling_le hAne (by
      have h1 := Finset.card_le_univ (A * A)
      rw [DihedralGroup.card] at h1
      rw [hcard]
      omega))
  refine ⟨N, D, hD, h1, ?_⟩
  have h2 := card_le_of_cover ha
  rw [hcard] at h2
  rw [DihedralGroup.nat_card]
  nlinarith

end MathlibExtTest.GroupTheory.BreuillardGreenTaoSmallDoubling
