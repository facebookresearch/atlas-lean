/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.CharacteristicPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.MatroidReducedCharacteristicPolynomial

/-!
# Log-concavity of the characteristic polynomial of a matroid (Stanley, Problem 25(a))

`characteristicPolynomialLogConcave_holds` proves the Heron–Rota–Welsh conjecture: for every finite
matroid, the absolute values of the coefficients of the characteristic polynomial form a log-concave
sequence.

R. P. Stanley, Positivity Problems and Conjectures in Algebraic Combinatorics, Problem 25
(Read–Hoggar–Welsh–Mason): are the following sequences unimodal or log-concave for every finite
graph or matroid? (a) The absolute values of the coefficients of the chromatic polynomial of a
graph, or more generally of the characteristic polynomial of a matroid. (b) The numbers of
`i`-element independent sets of a matroid. (c) The Whitney numbers of the second kind of a geometric
lattice.

Source: R. P. Stanley, Positivity Problems and Conjectures in Algebraic Combinatorics (1999),
Problem 25 (Read–Hoggar–Welsh–Mason conjectures). UnsolvedMath record UM-00801200 (`AMR-156-0026`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Only part (a) is formalized, for matroids (the chromatic polynomial of a graph is the characteristic
polynomial of its cycle matroid up to a power of `λ`). The characteristic polynomial is Rota's
`χ_M(λ) = ∑_{I ⊆ E} (-1)^{|I|} λ^{r(E) - r(I)}` (the definition used by Adiprasito–Huh–Katz), with
ranks from Mathlib's `Matroid.eRk`; `w_k` is the absolute value of the coefficient of `λ^{r - k}`,
`r = r(E)`, extended by `0` past the degree, and log-concavity is `w_{k-1} w_{k+1} ≤ w_k²` for `k ≥
1`. Part (b) is implied by `strong_mason_conjecture` in
`MathlibExt/Combinatorics/Matroid/StrongMason.lean` (ultra-log-concavity of the independent-set
numbers), so it is not restated; part (c) is still open (only top-heaviness is known) and is not
formalized.
-/

namespace MathlibExt.Combinatorics.MatroidCharacteristicPolynomialLogConcaveAMR156Problem0026Wanted

open MathlibExt.Combinatorics.MatroidReducedCharacteristicPolynomialWanted

variable {α : Type*} (M : Matroid α)

/-! ### Signed counts of the sets of large rank -/

/-- The sum of `(-1) ^ (|I| + r(B) + n)` over the subsets `I` of `A` for which `B ∪ I` has rank at
least `n`. -/
private noncomputable def signedCount (A : Finset α) (B : Set α) (n : ℕ) : ℤ :=
  ∑ I ∈ A.powerset, if n ≤ finRank M (B ∪ I) then (-1) ^ (I.card + finRank M B + n) else 0

private theorem finRank_empty : finRank M ∅ = 0 := by simp [finRank]

/-- Deletion–contraction for an element `e` that raises the rank of `B`. -/
private theorem signedCount_insert [DecidableEq α] {A : Finset α} {B : Set α} {e : α} (he : e ∉ A)
    (h : finRank M (insert e B) = finRank M B + 1) (n : ℕ) :
    signedCount M (insert e A) B n = signedCount M A B n + signedCount M A (insert e B) n := by
  rw [signedCount, Finset.sum_powerset_insert he, signedCount, signedCount]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.card_insert_of_notMem fun h => he (Finset.mem_powerset.1 hI h), Finset.coe_insert,
    Set.union_insert, ← Set.insert_union, h, add_assoc I.card, add_comm 1]

/-- If `e` never decides whether the rank is at least `n`, the subsets with and without `e`
cancel. -/
private theorem signedCount_insert_eq_zero [DecidableEq α] {A : Finset α} {B : Set α} {e : α}
    (he : e ∉ A) {n : ℕ} (h : ∀ Y, n ≤ finRank M (insert e B ∪ Y) ↔ n ≤ finRank M (B ∪ Y)) :
    signedCount M (insert e A) B n = 0 := by
  rw [signedCount, Finset.sum_powerset_insert he, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun I hI => ?_
  rw [Finset.card_insert_of_notMem fun h => he (Finset.mem_powerset.1 hI h), Finset.coe_insert,
    Set.union_insert, ← Set.insert_union]
  simp only [h]
  split_ifs <;> ring

variable [M.Finite]

private theorem finRank_mono {X Y : Set α} (h : X ⊆ Y) : finRank M X ≤ finRank M Y :=
  ENat.toNat_le_toNat (M.eRk_mono h) (M.isRkFinite_set Y).eRk_lt_top.ne

/-- An element raises the rank of `B` by one or changes the rank of no set containing `B`. -/
private theorem finRank_insert (e : α) (B : Set α) :
    finRank M (insert e B) = finRank M B + 1 ∨
      ∀ Y, finRank M (insert e B ∪ Y) = finRank M (B ∪ Y) := by
  by_cases he : e ∈ M.E \ M.closure B
  · left
    rw [finRank, M.eRk_insert_eq_add_one he,
      ENat.toNat_add (M.isRkFinite_set B).eRk_lt_top.ne (by simp)]
    rfl
  · right
    intro Y
    by_cases heE : e ∈ M.E
    · have hB : e ∈ M.closure B := by_contra fun h => he ⟨heE, h⟩
      rw [finRank, ← M.eRk_union_closure_left_eq, M.closure_insert_eq_of_mem_closure hB,
        M.eRk_union_closure_left_eq, finRank]
    · rw [Set.insert_union, finRank, M.eRk_insert_of_notMem_ground _ heE, finRank]

private theorem signedCount_nonneg (A : Finset α) {B : Set α} {n : ℕ} (hn : finRank M B ≤ n) :
    0 ≤ signedCount M A B n := by
  classical
  induction A using Finset.induction_on generalizing B with
  | empty =>
    rcases hn.eq_or_lt with rfl | hlt
    · simp [signedCount, ← two_mul]
    · simp [signedCount, hlt.not_ge]
  | insert e A he ih =>
    rcases finRank_insert M e B with h | h
    · rcases hn.eq_or_lt with rfl | hlt
      · refine (signedCount_insert_eq_zero M he fun Y => iff_of_true ?_ ?_).ge
        · exact finRank_mono M ((Set.subset_insert e B).trans Set.subset_union_left)
        · exact finRank_mono M Set.subset_union_left
      · rw [signedCount_insert M he h]
        exact add_nonneg (ih hn) (ih (by omega))
    · exact (signedCount_insert_eq_zero M he fun Y => by rw [h]).ge

/-- In a loopless matroid, for `n ≥ 1`, adding ground set elements to `J` does not lower the signed
count. -/
private theorem signedCount_le_union [DecidableEq α] [M.Loopless] {n : ℕ} (hn : 1 ≤ n)
    (J A : Finset α) (hA : (A : Set α) ⊆ M.E) :
    signedCount M J ∅ n ≤ signedCount M (A ∪ J) ∅ n := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert e A he ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hA
    rw [Finset.insert_union]
    by_cases heJ : e ∈ A ∪ J
    · rw [Finset.insert_eq_of_mem heJ]
      exact ih hA.2
    · have hr : finRank M (insert e ∅) = finRank M ∅ + 1 := by
        simp [finRank, M.eRk_singleton_eq hA.1]
      rw [signedCount_insert M heJ hr]
      refine (ih hA.2).trans (le_add_of_nonneg_right (signedCount_nonneg M _ ?_))
      rw [hr, finRank_empty]
      exact hn

/-- The signed count of the subsets of the ground set of rank at least `n`. -/
private noncomputable def groundCount (n : ℕ) : ℤ :=
  signedCount M M.ground_finite.toFinset ∅ n

private theorem groundCount_nonneg (n : ℕ) : 0 ≤ groundCount M n :=
  signedCount_nonneg M _ (by simp [finRank_empty])

private theorem groundCount_pos [M.Loopless] {n : ℕ} (hn : 1 ≤ n) (hnr : n ≤ finRank M M.E) :
    0 < groundCount M n := by
  classical
  have hnr' : (n : ℕ∞) ≤ M.eRk M.E := by
    rw [← ENat.natCast_toNat (M.isRkFinite_set M.E).eRk_lt_top.ne]
    exact_mod_cast hnr
  obtain ⟨J, hJE, hJ, hJn⟩ := Matroid.le_eRk_iff.1 hnr'
  lift J to Finset α using M.ground_finite.subset hJE
  have hJn' : J.card = n := by simpa using hJn
  -- An independent set `J` with `n` elements has signed count `1`.
  have hval : signedCount M J ∅ n = 1 := by
    rw [signedCount, Finset.sum_eq_single J]
    · simp [finRank, hJ.eRk_eq_encard, hJn', ← two_mul]
    · intro I hI hne
      have hlt := Finset.card_lt_card ((Finset.mem_powerset.1 hI).ssubset_of_ne hne)
      have hle : finRank M (∅ ∪ I) ≤ I.card := by
        simpa [finRank] using ENat.toNat_le_toNat (M.eRk_le_encard I) (by simp)
      exact ite_eq_right (by omega)
    · simp
  have h := signedCount_le_union M hn J M.ground_finite.toFinset (by simp)
  rwa [Finset.union_eq_left.2 (by simpa using hJE), hval] at h

private theorem groundCount_eq_zero_of_isLoop {e : α} (he : M.IsLoop e) (n : ℕ) :
    groundCount M n = 0 := by
  classical
  rw [groundCount, ← Finset.insert_erase (M.ground_finite.mem_toFinset.2 he.mem_ground)]
  refine signedCount_insert_eq_zero M (Finset.notMem_erase _ _) fun Y => ?_
  rcases finRank_insert M e ∅ with h | h
  · simp [finRank, he.eRk_eq] at h
  · rw [h]

private theorem groundCount_zero (hE : M.E.Nonempty) : groundCount M 0 = 0 := by
  simpa [groundCount, signedCount, finRank_empty] using
    Finset.sum_powerset_neg_one_pow_card_of_nonempty (x := M.ground_finite.toFinset)
      (by simpa using hE)

private theorem groundCount_eq_zero_of_lt {n : ℕ} (hn : finRank M M.E < n) :
    groundCount M n = 0 := by
  refine Finset.sum_eq_zero fun I hI => ite_eq_right ?_
  have := finRank_mono M (X := ∅ ∪ I) (Y := M.E) (by simpa using hI)
  omega

/-! ### Coefficients as signed counts -/

private theorem charPolyCoeff_eq {k : ℕ} (hk : k ≤ finRank M M.E) :
    charPolyCoeff M (finRank M M.E - k) =
      (-1) ^ k * (groundCount M k + groundCount M (k + 1)) := by
  rw [charPolyCoeff, Finset.sum_filter, groundCount, groundCount, signedCount, signedCount,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hI : finRank M I ≤ finRank M M.E := finRank_mono M (by simpa using hI)
  have hsq : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by simp [← mul_pow]
  rw [Set.empty_union, finRank_empty, add_zero]
  split_ifs <;> first | omega | linear_combination -(-1) ^ I.card * hsq | ring

private theorem charPolyAbsCoeff_eq {k : ℕ} (hk : k ≤ finRank M M.E) :
    (charPolyAbsCoeff M k : ℤ) = groundCount M k + groundCount M (k + 1) := by
  rw [charPolyAbsCoeff, ite_eq_left hk, Int.natCast_natAbs, charPolyCoeff_eq M hk, abs_mul,
    abs_neg_one_pow, one_mul,
    abs_of_nonneg (add_nonneg (groundCount_nonneg M _) (groundCount_nonneg M _))]

private theorem reducedCharPolyCoeff_eq (hE : M.E.Nonempty) {k : ℕ} (hk : k ≤ finRank M M.E) :
    reducedCharPolyCoeff M k = groundCount M (k + 1) := by
  rw [reducedCharPolyCoeff]
  induction k with
  | zero =>
    have h := charPolyCoeff_eq M hk
    simpa [groundCount_zero M hE] using h
  | succ k ih =>
    have hsq : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by simp [← mul_pow]
    rw [Finset.sum_range_succ, charPolyCoeff_eq M hk, pow_succ]
    linear_combination -(ih (by omega)) +
      (groundCount M (k + 1) + groundCount M (k + 1 + 1)) * hsq

private theorem groundCount_logConcave (hE : M.E.Nonempty) (n : ℕ) :
    groundCount M n * groundCount M (n + 2) ≤ groundCount M (n + 1) ^ 2 := by
  rcases n with _ | n
  · rw [groundCount_zero M hE, zero_mul]
    exact sq_nonneg _
  rcases lt_or_ge (finRank M M.E) (n + 3) with hn | hn
  · rw [groundCount_eq_zero_of_lt M hn, mul_zero]
    exact sq_nonneg _
  · have h := reducedCharPolyCoeff_logConcave M (n + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel, reducedCharPolyCoeff_eq M hE (by omega),
      reducedCharPolyCoeff_eq M hE (by omega), reducedCharPolyCoeff_eq M hE (by omega)] at h

/-- Adding consecutive terms preserves log-concavity where the two middle terms are positive. -/
private theorem add_mul_add_le_sq {a b c d : ℤ} (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (h₁ : a * c ≤ b ^ 2) (h₂ : b * d ≤ c ^ 2) : (a + b) * (c + d) ≤ (b + c) ^ 2 := by
  have h : a * d ≤ b * c := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hb hc)
    calc a * d * (b * c) = a * c * (b * d) := by ring
      _ ≤ b ^ 2 * c ^ 2 := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = b * c * (b * c) := by ring
  linarith

/-- **Adiprasito–Huh–Katz theorem (Heron–Rota–Welsh conjecture).** For every finite matroid $M$
on a ground set $E$ with rank function $r$, let $w_k(M)$ be the absolute value of the coefficient
of $\lambda^{r(E) - k}$ in the characteristic polynomial
$\chi_M(\lambda) = \sum_{I \subseteq E} (-1)^{|I|} \lambda^{r(E) - r(I)}$ when $k \le r(E)$, and
$w_k(M) = 0$ when $k > r(E)$. Then $w_{k-1}(M) \, w_{k+1}(M) \le w_k(M)^2$ for every natural
number $k \ge 1$.

Resolved true: Adiprasito, Huh and Katz proved the Heron–Rota–Welsh conjecture: for every matroid
the absolute values `w_k` of the coefficients of the characteristic polynomial form a log-concave
sequence (K. Adiprasito, J. Huh and E. Katz, Hodge theory for combinatorial geometries, Ann. of
Math. 188 (2018), 381-452, Theorem 9.9(2) (arXiv numbering); §1, Conjecture 1.1 defines χ_M and
`w_k` as above; https://arxiv.org/abs/1511.02888). Earlier cases: matroids representable over a
field of characteristic `0`, which include graphs (J. Huh, Milnor numbers of projective
hypersurfaces and the chromatic polynomial of graphs, J. Amer. Math. Soc. 25 (2012), 907-927,
Theorem 3), and matroids realizable over some field (J. Huh and E. Katz, Log-concavity of
characteristic polynomials and the Bergman fan of matroids, Math. Ann. 354 (2012), 1103-1116,
Theorems 1.1 and 6.2). Source of the problem: R. P. Stanley, Positivity Problems and Conjectures in
Algebraic Combinatorics (1999), Problem 25 (Read–Hoggar–Welsh–Mason conjectures).
-/
public theorem characteristicPolynomialLogConcave_holds : characteristicPolynomialLogConcave := by
  intro α M _ k hk
  rcases lt_or_ge (finRank M M.E) (k + 1) with hr | hr
  · simp [charPolyAbsCoeff, hr.not_ge]
  by_cases hl : M.Loopless
  · have hE : M.E.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      simp [h, finRank_empty] at hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    zify
    rw [Nat.add_sub_cancel, charPolyAbsCoeff_eq M (by omega), charPolyAbsCoeff_eq M hr,
      charPolyAbsCoeff_eq M (by omega)]
    exact add_mul_add_le_sq (groundCount_pos M hk (by omega)) (groundCount_pos M (by omega) hr)
      (groundCount_nonneg M _) (groundCount_logConcave M hE k) (groundCount_logConcave M hE (k + 1))
  · -- With a loop every coefficient vanishes.
    rw [Matroid.loopless_iff_forall_not_isLoop] at hl
    push Not at hl
    obtain ⟨e, -, he⟩ := hl
    have h : (charPolyAbsCoeff M (k + 1) : ℤ) = 0 := by
      rw [charPolyAbsCoeff_eq M hr, groundCount_eq_zero_of_isLoop M he,
        groundCount_eq_zero_of_isLoop M he, add_zero]
    rw [Nat.cast_eq_zero.1 h, mul_zero]
    exact Nat.zero_le _

end MathlibExt.Combinatorics.MatroidCharacteristicPolynomialLogConcaveAMR156Problem0026Wanted
