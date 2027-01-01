/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SpoofLehmerFactorization
import Mathlib.Data.Multiset.Sort
import MathlibExt.NumberTheory.SpoofLehmerFactorizationLehmerEquationSolutionsCount
import MathlibExt.NumberTheory.SpoofLehmerFactorizationSpoofLehmerBaseNotModEqOnePrime
import MathlibExt.NumberTheory.SpoofLehmerFactorizationSpoofLehmerExponentsEqOne
import MathlibExt.NumberTheory.SpoofLehmerFactorizationSpoofLehmerLowerLeLeUpper

/-!
# Spoof Lehmer factorizations with at most six factors

The tables list the base multisets of all nontrivial spoof Lehmer factorizations with at most six
factors: 31 are odd and 45 are even.

## References

* [G. Molnar and G. Singh, *Spoof Lehmer Factorizations*
  (Theorem 7 and Tables 1–2)][molnarSingh2026spoof].
-/

namespace MetaMathlibExt

private theorem exists_bases {F : Multiset (ℕ × ℕ)} {k : ℤ}
    (hL : IsSpoofLehmer k F) (hnt : ¬ IsTrivialSpoof F) : ∃ x, F = spoofOfBases x := by
  refine ⟨F.map Prod.fst, ?_⟩
  rw [spoofOfBases, Multiset.map_map]
  exact (Multiset.map_id F).symm.trans (Multiset.map_congr rfl fun p hp =>
    Prod.ext rfl (spoofLehmer_exponents_eq_one F k hL hnt p hp))

private theorem bases_iff (x : Multiset ℕ) (k : ℤ) :
    IsSpoofLehmer k (spoofOfBases x) ∧ ¬ IsTrivialSpoof (spoofOfBases x) ↔
      2 ≤ x.card ∧ (∀ a ∈ x, 2 ≤ a) ∧
        k * (x.map fun a : ℕ => (a : ℤ) - 1).prod = (x.map fun a : ℕ => (a : ℤ)).prod - 1 := by
  simpa [spoofOfBases, Multiset.map_map, Function.comp_def] using
    isSpoofLehmer_nontrivial_iff_of_exponents_eq_one (spoofOfBases x) k (by simp [spoofOfBases])

private def rowBases (rows : List (List ℕ)) : Finset (Multiset ℕ) :=
  (rows.map fun l : List ℕ => (l : Multiset ℕ)).toFinset

-- Integer division supplies a witness; the equality checks the division is exact.
private abbrev ValidRow (l : List ℕ) : Prop :=
  let v := (l.map fun a : ℕ => (a : ℤ)).prod - 1
  let d := (l.map fun a : ℕ => (a : ℤ) - 1).prod
  2 ≤ l.length ∧ l.length ≤ 6 ∧ (∀ a ∈ l, 2 ≤ a) ∧ 0 < v / d ∧ v / d * d = v

private abbrev solutions (P : Multiset ℕ → Prop) : Set (Multiset ℕ) :=
  {x | 2 ≤ x.card ∧ x.card ≤ 6 ∧ IsLehmerEquationSolution x ∧ P x}

-- Distinct base multisets, rather than distinct lists, are what the count theorem counts.
private theorem rows_exhaust {P : Multiset ℕ → Prop} {n : ℕ} (rows : List (List ℕ))
    (hn : 0 < n) (hcount : (solutions P).ncard = n) (hcard : (rowBases rows).card = n)
    (hrows : ∀ l ∈ rows, ValidRow l ∧ P (l : Multiset ℕ)) :
    (rowBases rows : Set (Multiset ℕ)) = solutions P := by
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.finite_of_ncard_pos (hcount ▸ hn))
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨⟨h2, h6, hmin, hk, heq⟩, hP⟩ := hrows l hl
    exact ⟨h2, h6, ⟨hmin, _, hk, heq⟩, hP⟩
  · rw [Set.ncard_coe_finset, hcard, hcount]

private theorem table_of_bases {P : Multiset ℕ → Prop} {Q : Multiset (ℕ × ℕ) → Prop}
    (rows : List (List ℕ)) (hexhaust : (rowBases rows : Set (Multiset ℕ)) = solutions P)
    (hpar : ∀ x k, IsSpoofLehmer k (spoofOfBases x) → ¬ IsTrivialSpoof (spoofOfBases x) →
      (Q (spoofOfBases x) ↔ P x)) :
    {F : Multiset (ℕ × ℕ) | F.card ≤ 6 ∧ (∃ k, IsSpoofLehmer k F) ∧ ¬ IsTrivialSpoof F ∧ Q F} =
      {F | ∃ l ∈ rows, F = spoofOfBases (l : Multiset ℕ)} := by
  ext F
  constructor
  · rintro ⟨h6, ⟨k, hL⟩, hnt, hQ⟩
    obtain ⟨x, rfl⟩ := exists_bases hL hnt
    obtain ⟨h2, hmin, heq⟩ := (bases_iff x k).mp ⟨hL, hnt⟩
    have hk := (spoofLehmer_lower_le_le_upper _ (x.pairwise_sort (· ≤ ·)) k
      (by simpa only [Multiset.sort_eq] using hL) (by simpa only [Multiset.sort_eq] using hnt)).2.1
    have hx : x ∈ solutions P := ⟨h2, by simpa [spoofOfBases] using h6,
      ⟨hmin, k, by omega, heq⟩, (hpar x k hL hnt).mp hQ⟩
    rw [← hexhaust] at hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    have hx : (l : Multiset ℕ) ∈ solutions P := hexhaust ▸
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
    obtain ⟨h2, h6, ⟨hmin, k, _, heq⟩, hP⟩ := hx
    obtain ⟨hL, hnt⟩ := (bases_iff _ k).mpr ⟨h2, hmin, heq⟩
    exact ⟨by simpa [spoofOfBases] using h6, ⟨k, hL⟩, hnt, (hpar _ k hL hnt).mpr hP⟩

private theorem not_odd_iff_even_bases (x : Multiset ℕ) (k : ℤ)
    (hL : IsSpoofLehmer k (spoofOfBases x)) (hnt : ¬ IsTrivialSpoof (spoofOfBases x)) :
    ¬ IsOddSpoof (spoofOfBases x) ↔ ∀ a ∈ x, Even a := by
  refine ⟨(spoofLehmer_base_not_modEq_one_prime x k hL hnt).2, ?_⟩
  intro he ho
  have hne : x ≠ 0 := by rintro rfl; simp [IsTrivialSpoof, spoofOfBases] at hnt
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  exact (Nat.not_odd_iff_even.mpr (he a ha)) (ho (a, 1) (Multiset.mem_map_of_mem _ ha))

/-- **Spoof Lehmer factorizations with at most six factors.** Let $F$ be a finite multiset of pairs
(base, exponent) of natural numbers with at most $6$ elements. Then $F$ is a nontrivial odd spoof
$k$-Lehmer factorization for some integer $k$ if and only if every exponent of $F$ is $1$ and the
multiset of bases of $F$ is one of the following $31$, written as tuples: $(3, 3)$, $(3, 5, 15)$,
$(3, 5, 17, 255)$, $(3, 3, 3, 3)$, $(3, 5, 17, 257, 65535)$, $(3, 5, 17, 285, 2507)$,
$(5, 5, 5, 43, 5375)$, $(5, 5, 9, 9, 89)$, $(3, 5, 17, 257, 65537, 4294967295)$,
$(3, 5, 17, 257, 65555, 226112997)$, $(3, 5, 17, 257, 65717, 23794275)$,
$(3, 5, 17, 257, 68975, 1314417)$, $(3, 5, 17, 353, 929, 83623935)$, $(3, 5, 17, 377, 1217, 2295)$,
$(3, 5, 17, 395, 1059, 2303)$, $(3, 5, 33, 53, 69, 8343)$, $(3, 9, 9, 23, 131, 732159)$,
$(5, 5, 5, 43, 5377, 28901375)$, $(5, 5, 5, 43, 5387, 2632285)$, $(5, 5, 5, 43, 5407, 937505)$,
$(5, 5, 5, 43, 5477, 291475)$, $(5, 5, 5, 43, 5717, 90115)$, $(5, 5, 5, 43, 6215, 39817)$,
$(5, 5, 5, 43, 6487, 31385)$, $(5, 5, 5, 43, 8507, 14605)$, $(5, 5, 5, 45, 807, 267023)$,
$(5, 5, 5, 47, 453, 2661375)$, $(5, 5, 5, 47, 457, 50659)$, $(5, 5, 5, 65, 129, 2325)$,
$(5, 7, 7, 7, 133, 228095)$ and $(3, 3, 5, 5, 9, 89)$. Also, $F$ is a nontrivial spoof $k$-Lehmer
factorization for some integer $k$ and $F$ is even (some base is even) if and only if every exponent
of $F$ is $1$ and the multiset of bases of $F$ is one of the following $45$, written as tuples:
$(2, 2)$, $(2, 4, 8)$, $(2, 2, 4)$, $(2, 2, 2)$, $(2, 4, 10, 80)$, $(2, 2, 6, 24)$, $(2, 2, 4, 4)$,
$(2, 2, 2, 8)$, $(2, 2, 2, 2)$, $(2, 4, 10, 82, 6560)$, $(2, 4, 10, 92, 670)$,
$(2, 4, 10, 100, 422)$, $(2, 4, 10, 112, 290)$, $(2, 2, 6, 26, 624)$, $(2, 2, 8, 12, 384)$,
$(2, 2, 2, 10, 80)$, $(2, 2, 2, 4, 32)$, $(2, 2, 2, 2, 16)$, $(2, 2, 2, 2, 6)$, $(2, 2, 2, 2, 4)$,
$(2, 2, 2, 2, 2)$, $(2, 4, 10, 82, 6562, 43046720)$, $(2, 4, 10, 82, 12440, 13882)$,
$(2, 4, 10, 88, 1120, 9944)$, $(2, 4, 26, 26, 26, 8272)$, $(2, 8, 8, 8, 206, 210944)$,
$(2, 2, 6, 26, 626, 390624)$, $(2, 2, 6, 42, 62, 2156)$, $(2, 2, 8, 12, 386, 148224)$,
$(2, 2, 8, 12, 404, 8166)$, $(2, 2, 8, 12, 416, 5154)$, $(2, 2, 8, 12, 636, 974)$,
$(2, 2, 12, 14, 18, 206)$, $(2, 2, 2, 10, 82, 6560)$, $(2, 2, 2, 10, 92, 670)$,
$(2, 2, 2, 10, 100, 422)$, $(2, 2, 2, 10, 112, 290)$, $(2, 2, 2, 4, 34, 1088)$,
$(2, 2, 2, 4, 38, 244)$, $(2, 2, 2, 6, 8, 384)$, $(2, 2, 2, 4, 8, 16)$, $(2, 2, 2, 2, 18, 288)$,
$(2, 2, 2, 2, 6, 6)$, $(2, 2, 2, 2, 2, 32)$ and $(2, 2, 2, 2, 2, 2)$.

The source further attributes $11$ of the odd and $27$ of the even factorizations to the families of
its Examples 2–5, leaving $20$ and $18$ sporadic ones; that attribution is not part of this
statement.

Source: Grant Molnar and Guntas Singh, *Spoof Lehmer Factorizations*, INTEGERS 26 (2026),
Article A33, Theorem 7 (`integers-2026-A33-thm-7`). -/
public theorem spoofLehmer_atMostSix_tables :
    {F : Multiset (ℕ × ℕ) | Multiset.card F ≤ 6 ∧
      (∃ k : ℤ, IsSpoofLehmer k F) ∧ ¬ IsTrivialSpoof F ∧ IsOddSpoof F} =
      {F | ∃ l ∈ ([
      [3, 3], [3, 5, 15], [3, 5, 17, 255], [3, 3, 3, 3], [3, 5, 17, 257, 65535],
      [3, 5, 17, 285, 2507], [5, 5, 5, 43, 5375], [5, 5, 9, 9, 89],
      [3, 5, 17, 257, 65537, 4294967295], [3, 5, 17, 257, 65555, 226112997],
      [3, 5, 17, 257, 65717, 23794275], [3, 5, 17, 257, 68975, 1314417],
      [3, 5, 17, 353, 929, 83623935], [3, 5, 17, 377, 1217, 2295], [3, 5, 17, 395, 1059, 2303],
      [3, 5, 33, 53, 69, 8343], [3, 9, 9, 23, 131, 732159], [5, 5, 5, 43, 5377, 28901375],
      [5, 5, 5, 43, 5387, 2632285], [5, 5, 5, 43, 5407, 937505], [5, 5, 5, 43, 5477, 291475],
      [5, 5, 5, 43, 5717, 90115], [5, 5, 5, 43, 6215, 39817], [5, 5, 5, 43, 6487, 31385],
      [5, 5, 5, 43, 8507, 14605], [5, 5, 5, 45, 807, 267023], [5, 5, 5, 47, 453, 2661375],
      [5, 5, 5, 47, 457, 50659], [5, 5, 5, 65, 129, 2325], [5, 7, 7, 7, 133, 228095],
      [3, 3, 5, 5, 9, 89]] : List (List ℕ)),
        F = spoofOfBases (l : Multiset ℕ)} ∧
    {F : Multiset (ℕ × ℕ) | Multiset.card F ≤ 6 ∧
      (∃ k : ℤ, IsSpoofLehmer k F) ∧ ¬ IsTrivialSpoof F ∧ ¬ IsOddSpoof F} =
      {F | ∃ l ∈ ([
      [2, 2], [2, 4, 8], [2, 2, 4], [2, 2, 2], [2, 4, 10, 80], [2, 2, 6, 24], [2, 2, 4, 4],
      [2, 2, 2, 8], [2, 2, 2, 2], [2, 4, 10, 82, 6560], [2, 4, 10, 92, 670], [2, 4, 10, 100, 422],
      [2, 4, 10, 112, 290], [2, 2, 6, 26, 624], [2, 2, 8, 12, 384], [2, 2, 2, 10, 80],
      [2, 2, 2, 4, 32], [2, 2, 2, 2, 16], [2, 2, 2, 2, 6], [2, 2, 2, 2, 4], [2, 2, 2, 2, 2],
      [2, 4, 10, 82, 6562, 43046720], [2, 4, 10, 82, 12440, 13882], [2, 4, 10, 88, 1120, 9944],
      [2, 4, 26, 26, 26, 8272], [2, 8, 8, 8, 206, 210944], [2, 2, 6, 26, 626, 390624],
      [2, 2, 6, 42, 62, 2156], [2, 2, 8, 12, 386, 148224], [2, 2, 8, 12, 404, 8166],
      [2, 2, 8, 12, 416, 5154], [2, 2, 8, 12, 636, 974], [2, 2, 12, 14, 18, 206],
      [2, 2, 2, 10, 82, 6560], [2, 2, 2, 10, 92, 670], [2, 2, 2, 10, 100, 422],
      [2, 2, 2, 10, 112, 290], [2, 2, 2, 4, 34, 1088], [2, 2, 2, 4, 38, 244], [2, 2, 2, 6, 8, 384],
      [2, 2, 2, 4, 8, 16], [2, 2, 2, 2, 18, 288], [2, 2, 2, 2, 6, 6], [2, 2, 2, 2, 2, 32],
      [2, 2, 2, 2, 2, 2]] : List (List ℕ)),
        F = spoofOfBases (l : Multiset ℕ)} := by
  constructor
  · apply table_of_bases (P := fun x => ∀ a ∈ x, Odd a)
    · exact rows_exhaust _ (by decide : 0 < 31) lehmerEquation_solutions_count.2.1
        (by decide +kernel) (by decide +kernel)
    · intros
      simp [IsOddSpoof, spoofOfBases]
  · apply table_of_bases (P := fun x => ∀ a ∈ x, Even a)
    · exact rows_exhaust _ (by decide : 0 < 45) lehmerEquation_solutions_count.2.2
        (by decide +kernel) (by decide +kernel)
    · exact not_odd_iff_even_bases

end MetaMathlibExt
