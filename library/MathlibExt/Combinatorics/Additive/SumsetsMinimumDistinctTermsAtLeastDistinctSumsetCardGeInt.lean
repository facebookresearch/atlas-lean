/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.AtLeastDistinctSumset
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Finset.Sort
import MathlibExt.Combinatorics.Additive.RestrictedSumsetCardinality
import MathlibExt.Combinatorics.Additive.NathansonRestrictedSumset

/-!
# Lower bound and inverse theorem for sums with at least `r` distinct terms in `ℤ`

For a finite set `A` of integers with `|A| = k` and natural numbers `r, h` with
`1 ≤ r ≤ k`, `r ≤ h` and `2 ≤ h` (so `A` is nonempty), the set `h^{(≥ r)} A` of sums of `h`
elements of `A` with at least `r` distinct terms has at least `h * (k - 1) - r * (r - 1) + 1`
elements. If equality holds and either `2 ≤ k` and `r + 2 ≤ h`, or `5 ≤ k`, `2 ≤ r ≤ k - 2` and
`h ∈ {r, r + 1}`, then `A` is an arithmetic progression of length `k`.

The lower bound combines the decomposition `h^{(≥ r)} A = (h - r) A + r^∧ A` with the
Cauchy–Davenport bound for integers, the iterated-sumset bound `|n A| ≥ n * (k - 1) + 1`, and
Nathanson's bound `|r^∧ A| ≥ r * (k - r) + 1`. For the inverse, equality forces both summands
to be minimal: with `r + 2 ≤ h` the minimal `(h - r)`-fold sumset descends to a minimal double,
which forces an arithmetic progression, while with `5 ≤ k` and `2 ≤ r ≤ k - 2` the minimal
restricted sumset forces one by Nathanson's inverse theorem.

## Main statements

* `MetaMathlibExt.atLeastDistinctSumset_card_ge_int`

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 12, equation (7) (`integers-2025-A12-thm-12`).
-/

namespace MetaMathlibExt

open scoped Pointwise

/-- Iterated sumsets of a nonempty finite set of integers satisfy
`n * (|A| - 1) + 1 ≤ |n • A|`, by induction from the Cauchy–Davenport bound. -/
private theorem card_nsmul_ge (A : Finset ℤ) (hA : A.Nonempty) (n : ℕ) :
    n * (A.card - 1) + 1 ≤ (n • A).card := by
  induction n with
  | zero =>
    have hpos : 0 < ((0 : ℕ) • A).card := hA.nsmul.card_pos
    omega
  | succ n ih =>
    have hne : (n • A).Nonempty := hA.nsmul
    rw [succ_nsmul]
    have hcd := cauchy_davenport_of_isAddTorsionFree hne hA
    have hk : 1 ≤ A.card := hA.card_pos
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Restricted sumsets of a nonempty finite set of integers satisfy
`r * (|A| - r) + 1 ≤ |r^∧ A|` for `1 ≤ r ≤ |A|`, from Nathanson's integer bound. -/
private theorem card_restrictedSumset_ge (A : Finset ℤ) (hA : A.Nonempty) (r : ℕ)
    (hr : 1 ≤ r) (hrk : r ≤ A.card) : r * (A.card - r) + 1 ≤ (restrictedSumset r A).card := by
  have h := (card_restrictedSumset_ge_and_eq_iff_ap r A hA hr hrk).1
  have hle : r * r ≤ r * A.card := Nat.mul_le_mul_left r hrk
  have hcast : ((r * (A.card - r) + 1 : ℕ) : ℤ) = (r : ℤ) * A.card - (r : ℤ) ^ 2 + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.mul_sub_left_distrib, Nat.cast_sub hle, Nat.cast_mul,
      Nat.cast_mul, pow_two]
  have h' : ((r * (A.card - r) + 1 : ℕ) : ℤ) ≤ ((restrictedSumset r A).card : ℤ) := by
    rw [hcast]
    exact h
  exact_mod_cast h'

/-- The restricted sumset `r^∧ A` is nonempty when `r ≤ |A|`. -/
private theorem nonempty_restrictedSumset (A : Finset ℤ) (r : ℕ) (hrk : r ≤ A.card) :
    (restrictedSumset r A).Nonempty := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hrk
  refine ⟨∑ a ∈ B, a, ?_⟩
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_powersetCard]
  exact ⟨B, ⟨hBA, hB⟩, rfl⟩

/-- Splitting the target bound across the decomposition
`h^{(≥ r)} A = (h - r) • A + r^∧ A`. -/
private theorem key_card_identity (k h r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) (hrh : r ≤ h) :
    (h - r) * (k - 1) + 1 + (r * (k - r) + 1) - 1
      = h * (k - 1) - r * (r - 1) + 1 := by
  have e1 : (h - r) + r = h := Nat.sub_add_cancel hrh
  have e5 : (k - r) + (r - 1) = k - 1 := by omega
  have e6 : r * (k - r) + r * (r - 1) = r * (k - 1) := by rw [← Nat.mul_add, e5]
  have e7 : h * (k - 1) = (h - r) * (k - 1) + r * (k - 1) := by
    have hmul := Nat.add_mul (h - r) r (k - 1)
    rw [e1] at hmul
    exact hmul
  omega

/-- A minimal `j`-fold sumset with `3 ≤ j` has a minimal `(j - 1)`-fold sumset below it,
since `j • A = (j - 1) • A + A` and both summands meet the Cauchy–Davenport bound. -/
private theorem step_down (A : Finset ℤ) (hA : A.Nonempty) (j : ℕ) (hj : 3 ≤ j)
    (heq : (j • A).card = j * (A.card - 1) + 1) :
    ((j - 1) • A).card = (j - 1) * (A.card - 1) + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, (Nat.sub_add_cancel (by omega : 1 ≤ j)).symm⟩
  rw [Nat.add_sub_cancel]
  rw [succ_nsmul] at heq
  have hne : (t • A).Nonempty := hA.nsmul
  have hcd := cauchy_davenport_of_isAddTorsionFree hne hA
  have hnsmul := card_nsmul_ge A hA t
  have hApos : 1 ≤ A.card := hA.card_pos
  have e : (t + 1) * (A.card - 1) = t * (A.card - 1) + (A.card - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A two-element set of integers is an arithmetic progression of length two. -/
private theorem isAP_of_card_two (A : Finset ℤ) (hk : A.card = 2) :
    (A : Set ℤ).IsAPOfLength A.card := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hk
  rw [Finset.card_pair hab]
  refine ⟨a, b - a, by simp [Finset.card_pair hab], ?_⟩
  ext x
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by rw [ENat.natCast_lt_natCast]; decide, by simp⟩
    · exact ⟨1, by rw [ENat.natCast_lt_natCast]; decide, by rw [one_nsmul]; omega⟩
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < 2 := ENat.natCast_lt_natCast.mp hn
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by rw [one_nsmul]; omega)

/-- A three-element set of integers with minimal double is an arithmetic progression:
the double then equals its five-element chain, forcing the middle element to bisect. -/
private theorem isAP_of_card_three_of_two_nsmul (A : Finset ℤ)
    (hk : A.card = 3) (h2A : (2 • A).card = 2 * (A.card - 1) + 1) :
    (A : Set ℤ).IsAPOfLength A.card := by
  rw [hk] at h2A ⊢
  have h2A5 : (2 • A).card = 5 := by omega
  let f (i : ℕ) := if hi : i < 3 then A.orderEmbOfFin hk ⟨i, hi⟩ else 0
  have enum (i : ℕ) (hi : i < 3) : f i = A.orderEmbOfFin hk ⟨i, hi⟩ := by simp [f, hi]
  have hmono : StrictMonoOn f (↑(Finset.range 3) : Set ℕ) := by
    intro i hi j hj hij
    rw [enum i (Finset.mem_range.mp (Finset.mem_coe.mp hi)),
      enum j (Finset.mem_range.mp (Finset.mem_coe.mp hj))]
    exact (A.orderEmbOfFin hk).strictMono hij
  have m01 : f 0 < f 1 := hmono (by simp) (by simp) (by simp)
  have m12 : f 1 < f 2 := hmono (by simp) (by simp) (by simp)
  have hmem : ∀ j (hj : j < 3), f j ∈ A := fun j hj => by
    rw [enum j hj]
    exact Finset.orderEmbOfFin_mem A hk ⟨j, hj⟩
  set C : Finset ℤ := {f 0 + f 0, f 0 + f 1, f 0 + f 2, f 1 + f 2, f 2 + f 2} with hCdef
  have hCcard : C.card = 5 := by
    rw [hCdef]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_singleton]
  have hCsub : C ⊆ 2 • A := by
    intro x hx
    simp only [hCdef, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rw [two_nsmul] <;>
      exact Finset.add_mem_add (hmem _ (by omega)) (hmem _ (by omega))
  have hCeq : C = 2 • A := Finset.eq_of_subset_of_card_le hCsub (by omega)
  have heq12 : f 1 + f 1 = f 0 + f 2 := by
    have hmemC : f 1 + f 1 ∈ C := by
      rw [hCeq, two_nsmul]
      exact Finset.add_mem_add (hmem 1 (by omega)) (hmem 1 (by omega))
    simp only [hCdef, Finset.mem_insert, Finset.mem_singleton] at hmemC
    rcases hmemC with h | h | h | h | h <;> omega
  set d := f 1 - f 0 with hd
  refine ⟨f 0, d, by simp [hk], ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ : x ∈ Set.range (A.orderEmbOfFin hk) := by simpa using hx
    obtain ⟨v, hv⟩ := i
    refine ⟨v, by rw [ENat.natCast_lt_natCast]; exact hv, ?_⟩
    rw [← enum v hv]
    have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · simp
    · rw [one_nsmul]; omega
    · rw [nsmul_eq_mul]; omega
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < 3 := ENat.natCast_lt_natCast.mp hn
    have hn012 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn012 with rfl | rfl | rfl
    · simpa using hmem 0 (by omega)
    · have e1 : f 0 + 1 • d = f 1 := by rw [one_nsmul]; omega
      rw [e1]; exact Finset.mem_coe.mpr (hmem 1 (by omega))
    · have e2 : f 0 + 2 • d = f 2 := by rw [nsmul_eq_mul]; omega
      rw [e2]; exact Finset.mem_coe.mpr (hmem 2 (by omega))

/-- A four-element set of integers with minimal double is an arithmetic progression:
the double then equals its seven-element chain, forcing all three gaps to agree. -/
private theorem isAP_of_card_four_of_two_nsmul (A : Finset ℤ)
    (hk : A.card = 4) (h2A : (2 • A).card = 2 * (A.card - 1) + 1) :
    (A : Set ℤ).IsAPOfLength A.card := by
  rw [hk] at h2A ⊢
  have h2A7 : (2 • A).card = 7 := by omega
  let f (i : ℕ) := if hi : i < 4 then A.orderEmbOfFin hk ⟨i, hi⟩ else 0
  have enum (i : ℕ) (hi : i < 4) : f i = A.orderEmbOfFin hk ⟨i, hi⟩ := by simp [f, hi]
  have hmono : StrictMonoOn f (↑(Finset.range 4) : Set ℕ) := by
    intro i hi j hj hij
    rw [enum i (Finset.mem_range.mp (Finset.mem_coe.mp hi)),
      enum j (Finset.mem_range.mp (Finset.mem_coe.mp hj))]
    exact (A.orderEmbOfFin hk).strictMono hij
  have m01 : f 0 < f 1 := hmono (by simp) (by simp) (by simp)
  have m12 : f 1 < f 2 := hmono (by simp) (by simp) (by simp)
  have m23 : f 2 < f 3 := hmono (by simp) (by simp) (by simp)
  have hmem : ∀ j (hj : j < 4), f j ∈ A := fun j hj => by
    rw [enum j hj]
    exact Finset.orderEmbOfFin_mem A hk ⟨j, hj⟩
  set C : Finset ℤ := {f 0 + f 0, f 0 + f 1, f 0 + f 2, f 0 + f 3, f 1 + f 3, f 2 + f 3,
    f 3 + f 3} with hCdef
  have hCcard : C.card = 7 := by
    rw [hCdef]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    rw [Finset.card_singleton]
  have hCsub : C ⊆ 2 • A := by
    intro x hx
    simp only [hCdef, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [two_nsmul] <;>
      exact Finset.add_mem_add (hmem _ (by omega)) (hmem _ (by omega))
  have hCeq : C = 2 • A := Finset.eq_of_subset_of_card_le hCsub (by omega)
  have hinter2 : f 1 + f 2 = f 0 + f 3 := by
    have hmemC : f 1 + f 2 ∈ C := by
      rw [hCeq, two_nsmul]
      exact Finset.add_mem_add (hmem 1 (by omega)) (hmem 2 (by omega))
    simp only [hCdef, Finset.mem_insert, Finset.mem_singleton] at hmemC
    rcases hmemC with h | h | h | h | h | h | h <;> omega
  have heq1 : f 1 + f 1 = f 0 + f 2 := by
    have hmemC : f 1 + f 1 ∈ C := by
      rw [hCeq, two_nsmul]
      exact Finset.add_mem_add (hmem 1 (by omega)) (hmem 1 (by omega))
    simp only [hCdef, Finset.mem_insert, Finset.mem_singleton] at hmemC
    rcases hmemC with h | h | h | h | h | h | h
    · omega
    · omega
    · exact h
    · omega
    · omega
    · omega
    · omega
  set d := f 1 - f 0 with hd
  refine ⟨f 0, d, by simp [hk], ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ : x ∈ Set.range (A.orderEmbOfFin hk) := by simpa using hx
    obtain ⟨v, hv⟩ := i
    refine ⟨v, by rw [ENat.natCast_lt_natCast]; exact hv, ?_⟩
    rw [← enum v hv]
    have h4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · simp
    · rw [one_nsmul]; omega
    · rw [nsmul_eq_mul]; omega
    · rw [nsmul_eq_mul]; omega
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < 4 := ENat.natCast_lt_natCast.mp hn
    have hn0123 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn0123 with rfl | rfl | rfl | rfl
    · simpa using hmem 0 (by omega)
    · have e1 : f 0 + 1 • d = f 1 := by rw [one_nsmul]; omega
      rw [e1]; exact Finset.mem_coe.mpr (hmem 1 (by omega))
    · have e2 : f 0 + 2 • d = f 2 := by rw [nsmul_eq_mul]; omega
      rw [e2]; exact Finset.mem_coe.mpr (hmem 2 (by omega))
    · have e3 : f 0 + 3 • d = f 3 := by rw [nsmul_eq_mul]; omega
      rw [e3]; exact Finset.mem_coe.mpr (hmem 3 (by omega))

/-- A set of at least five integers with minimal double is an arithmetic progression:
twice the minimum and twice the maximum lie outside the restricted double, forcing it
minimal, so Nathanson's inverse theorem applies. -/
private theorem isAP_of_two_nsmul_of_five_le (A : Finset ℤ) (hA : A.Nonempty)
    (hk : 5 ≤ A.card) (h2A : (2 • A).card = 2 * (A.card - 1) + 1) :
    (A : Set ℤ).IsAPOfLength A.card := by
  set m := A.min' hA with hmdef
  set M := A.max' hA with hMdef
  have hmin : m ∈ A := Finset.min'_mem A hA
  have hmax : M ∈ A := Finset.max'_mem A hA
  have hlt : m < M := Finset.min'_lt_max'_of_card A (by omega)
  have h2 : (2 : ℕ) • A = A + A := two_nsmul A
  have hsub : restrictedSumset 2 A ⊆ 2 • A := by
    intro x hx
    simp only [restrictedSumset, Finset.mem_image, Finset.mem_powersetCard] at hx
    obtain ⟨B, ⟨hBA, hB⟩, rfl⟩ := hx
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hB
    rw [Finset.sum_pair hab, h2]
    exact Finset.add_mem_add (hBA (by simp)) (hBA (by simp))
  have h2min : m + m ∈ 2 • A := by
    rw [h2]
    exact Finset.add_mem_add hmin hmin
  have h2max : M + M ∈ 2 • A := by
    rw [h2]
    exact Finset.add_mem_add hmax hmax
  have h2min_ne : m + m ∉ restrictedSumset 2 A := by
    intro hcon
    simp only [restrictedSumset, Finset.mem_image, Finset.mem_powersetCard] at hcon
    obtain ⟨B, ⟨hBA, hB⟩, hsum⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hB
    rw [Finset.sum_pair hab] at hsum
    have ha : m ≤ a := Finset.min'_le A a (hBA (by simp))
    have hb : m ≤ b := Finset.min'_le A b (hBA (by simp))
    omega
  have h2max_ne : M + M ∉ restrictedSumset 2 A := by
    intro hcon
    simp only [restrictedSumset, Finset.mem_image, Finset.mem_powersetCard] at hcon
    obtain ⟨B, ⟨hBA, hB⟩, hsum⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hB
    rw [Finset.sum_pair hab] at hsum
    have ha : a ≤ M := Finset.le_max' A a (hBA (by simp))
    have hb : b ≤ M := Finset.le_max' A b (hBA (by simp))
    omega
  have hpair : ({m + m, M + M} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have hsub2 : ({m + m, M + M} : Finset ℤ) ⊆ 2 • A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h2min
    · exact h2max
  have hsub3 : restrictedSumset 2 A ⊆ (2 • A) \ {m + m, M + M} := by
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨hsub hx, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro heq; rw [heq] at hx; exact h2min_ne hx
    · intro heq; rw [heq] at hx; exact h2max_ne hx
  have hle : (restrictedSumset 2 A).card ≤ (2 • A).card - 2 := by
    calc (restrictedSumset 2 A).card ≤ ((2 • A) \ {m + m, M + M}).card :=
          Finset.card_le_card hsub3
      _ = (2 • A).card - 2 := by rw [Finset.card_sdiff_of_subset hsub2, hpair]
  have hge := card_restrictedSumset_ge A hA 2 (by omega) (by omega)
  have hforced : (restrictedSumset 2 A).card = 2 * A.card - 2 ^ 2 + 1 := by omega
  exact nathanson_restrictedSumset_inverse A hk 2 (by omega) (by omega) hforced

set_option linter.unusedVariables false in
/-- **Lower bound and inverse theorem for sums with at least $r$ distinct terms in $\mathbb{Z}$.**
Let $A$ be a finite set of integers with $|A| = k$, and let $r, h$ be natural numbers
with $1 \le r \le k$, $r \le h$ and $h \ge 2$. Write $h^{(\ge r)}A$ for the set of sums of $h$
elements of $A$, repetitions allowed, in which at least $r$ distinct elements occur. Then
$|h^{(\ge r)}A| \ge h(k - 1) - r(r - 1) + 1$. If equality holds and either $k \ge 2$ and
$h \ge r + 2$, or $k \ge 5$, $2 \le r \le k - 2$ and $h \in \{r, r + 1\}$, then $A$ is an
arithmetic progression of length $k$.

The hypotheses $1 \le r \le k$ force $A$ to be nonempty, which the source assumes; this is derived
here.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 12, equation (7) (`integers-2025-A12-thm-12`). -/
public theorem atLeastDistinctSumset_card_ge_int (A : Finset ℤ)
    (r h : ℕ) (hr : 1 ≤ r) (hrk : r ≤ A.card) (hrh : r ≤ h) (h2 : 2 ≤ h) :
    h * (A.card - 1) - r * (r - 1) + 1 ≤ (atLeastDistinctSumset h r A).card ∧
    ((atLeastDistinctSumset h r A).card = h * (A.card - 1) - r * (r - 1) + 1 →
      ((2 ≤ A.card ∧ r + 2 ≤ h) ∨
        (5 ≤ A.card ∧ 2 ≤ r ∧ r ≤ A.card - 2 ∧ (h = r ∨ h = r + 1))) →
      (A : Set ℤ).IsAPOfLength A.card) := by
  -- `1 ≤ r ≤ A.card` forces `A` to be nonempty.
  have hApos : 1 ≤ A.card := by omega
  have hA : A.Nonempty := Finset.card_pos.mp hApos
  have hdecomp := atLeastDistinctSumset_eq_nsmul_add_restrictedSumset A r h hr hrk hrh
  have hXne : ((h - r) • A).Nonempty := hA.nsmul
  have hYne : (restrictedSumset r A).Nonempty := nonempty_restrictedSumset A r hrk
  have hcd := cauchy_davenport_of_isAddTorsionFree hXne hYne
  have hnsmul := card_nsmul_ge A hA (h - r)
  have hrest := card_restrictedSumset_ge A hA r hr hrk
  have hid := key_card_identity A.card h r hr hrk hrh
  rw [hdecomp]
  constructor
  · omega
  · intro heq hcase
    have hXeq : ((h - r) • A).card = (h - r) * (A.card - 1) + 1 := by omega
    have hYeq : (restrictedSumset r A).card = r * (A.card - r) + 1 := by omega
    rcases hcase with ⟨hk2, hge⟩ | ⟨hk5, hr2, hrk2, _⟩
    · have hn : 2 ≤ h - r := by omega
      have hdesc : ∀ t : ℕ, t ≤ h - r - 2 →
          ((h - r - t) • A).card = (h - r - t) * (A.card - 1) + 1 := by
        intro t
        induction t with
        | zero => intro _; simpa using hXeq
        | succ t ih =>
          intro ht
          have h3 : 3 ≤ h - r - t := by omega
          have hprev := ih (by omega : t ≤ h - r - 2)
          have hstep := step_down A hA (h - r - t) h3 hprev
          have hid2 : h - r - t - 1 = h - r - (t + 1) := by omega
          rw [← hid2]
          exact hstep
      have h2A : (2 • A).card = 2 * (A.card - 1) + 1 := by
        have hfin := hdesc (h - r - 2) le_rfl
        have hid3 : h - r - (h - r - 2) = 2 := by omega
        rw [hid3] at hfin
        exact hfin
      by_cases hk5 : 5 ≤ A.card
      · exact isAP_of_two_nsmul_of_five_le A hA hk5 h2A
      · have hklt : A.card < 5 := by omega
        have hcases : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
        rcases hcases with hkk | hkk | hkk
        · exact isAP_of_card_two A hkk
        · exact isAP_of_card_three_of_two_nsmul A hkk h2A
        · exact isAP_of_card_four_of_two_nsmul A hkk h2A
    · have hnat : (restrictedSumset r A).card = r * A.card - r ^ 2 + 1 := by
        rw [hYeq, Nat.mul_sub_left_distrib, pow_two]
      exact nathanson_restrictedSumset_inverse A hk5 r hr2 hrk2 hnat

end MetaMathlibExt
