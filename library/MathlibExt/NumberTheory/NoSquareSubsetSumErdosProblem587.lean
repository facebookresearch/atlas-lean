/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Subsets of `{1, …, N}` with no square subset sum (Erdős Problem 587)

Erdős Problem 587: what is the size of the largest `A ⊆ {1, …, N}` such that for every nonempty `S ⊆
A` the sum of the elements of `S` is not a square?
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Bertrand
import Mathlib.Combinatorics.Additive.SubsetSum
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

namespace MathlibExt.NumberTheory.NoSquareSubsetSumErdosProblem587Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #587, https://www.erdosproblems.com/587 (status
SOLVED). UnsolvedMath record UM-30006943 (`EP-587`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The answer is formalized as the known order: at least `c N^{1/3}` (Erdős' construction) and at most
`N^{1/3} (log N)^C` for all large `N` (Nguyen and Vu), so the maximum is `N^{1/3 + o(1)}`; the exact
size is not known. Compared with the formal-conjectures file `ErdosProblems/587.lean`, which states
only the Nguyen-Vu upper bound as a variant (no code imported).
-/

/-- No nonempty subset of `A` sums to a perfect square (`A` is square-sum-free in the sense of
Nguyen and Vu). -/
def HasNoSquareSubsetSum (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ¬ IsSquare (∑ n ∈ S, n)

/-- The largest size of a subset of `{1, …, N}` none of whose nonempty subsets sums to a square. -/
noncomputable def maxNoSquareSubsetSum (N : ℕ) : ℕ :=
  sSup {k | ∃ A ⊆ Finset.Icc 1 N, HasNoSquareSubsetSum A ∧ A.card = k}

/-- Erdős Problem 587, in the form of its solution: the largest subset of `{1, …, N}` with no
nonempty subset summing to a square has between `c N^{1/3}` and `N^{1/3} (log N)^C` elements for
all large `N`. -/
def maxNoSquareSubsetSumOrder : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
    c * (N : ℝ) ^ (1 / 3 : ℝ) ≤ maxNoSquareSubsetSum N ∧
      (maxNoSquareSubsetSum N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C

open Filter Finset

private lemma bddAbove_sizes (N : ℕ) :
    BddAbove {k | ∃ A ⊆ Finset.Icc 1 N, HasNoSquareSubsetSum A ∧ A.card = k} := by
  refine ⟨N, ?_⟩
  rintro k ⟨A, hA, -, rfl⟩
  simpa using Finset.card_le_card hA

private lemma hasNoSquareSubsetSum_empty : HasNoSquareSubsetSum ∅ := by
  intro S hS hne
  rw [Finset.subset_empty] at hS
  exact absurd hS hne.ne_empty

/-- Every subset of `{1, …, N}` with no square subset sum has at most `maxNoSquareSubsetSum N`
elements. -/
theorem card_le_maxNoSquareSubsetSum {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (h : HasNoSquareSubsetSum A) : A.card ≤ maxNoSquareSubsetSum N :=
  le_csSup (bddAbove_sizes N) ⟨A, hA, h, rfl⟩

/-- Some subset of `{1, …, N}` with no square subset sum has exactly `maxNoSquareSubsetSum N`
elements. -/
theorem exists_card_eq_maxNoSquareSubsetSum (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, HasNoSquareSubsetSum A ∧ A.card = maxNoSquareSubsetSum N :=
  Nat.sSup_mem (s := {k | ∃ A ⊆ Finset.Icc 1 N, HasNoSquareSubsetSum A ∧ A.card = k})
    ⟨0, ∅, Finset.empty_subset _, hasNoSquareSubsetSum_empty, rfl⟩ (bddAbove_sizes N)

/-- If every element of `A` is a positive multiple of a prime `p` and the elements of `A` sum to
less than `p ^ 2`, then no nonempty subset of `A` sums to a perfect square. -/
theorem hasNoSquareSubsetSum_of_prime_dvd {p : ℕ} (hp : p.Prime) {A : Finset ℕ}
    (hdvd : ∀ a ∈ A, p ∣ a) (hpos : ∀ a ∈ A, 0 < a) (hsum : ∑ a ∈ A, a < p ^ 2) :
    HasNoSquareSubsetSum A := by
  intro S hS hne ⟨r, hr⟩
  have hdvdS : p ∣ ∑ n ∈ S, n := Finset.dvd_sum fun a ha => hdvd a (hS ha)
  have hposS : 0 < ∑ n ∈ S, n := Finset.sum_pos (fun a ha => hpos a (hS ha)) hne
  have hle : ∑ n ∈ S, n ≤ ∑ a ∈ A, a := Finset.sum_le_sum_of_subset hS
  rw [hr] at hdvdS hposS hle
  obtain ⟨t, rfl⟩ : p ∣ r := ((Nat.Prime.dvd_mul hp).mp hdvdS).elim id id
  have ht : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at hposS
  have h1 : p ^ 2 ≤ p * t * (p * t) := by
    have : p * t * (p * t) = p ^ 2 * (t * t) := by ring
    rw [this]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos ht ht)
  exact absurd (h1.trans hle) (not_le.mpr hsum)

/-- If `2 k³ ≤ N`, then `k ≤ maxNoSquareSubsetSum N`. -/
theorem le_maxNoSquareSubsetSum {N k : ℕ} (hk : 2 * k ^ 3 ≤ N) : k ≤ maxNoSquareSubsetSum N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Nat.zero_le _
  -- Use the first `k` multiples of a prime `p` with `k² < p ≤ 2 k²`.
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k ^ 2) (by positivity)
  have hinj : Function.Injective (· * p) := fun a b h => Nat.eq_of_mul_eq_mul_right hp.pos h
  set A := (Finset.Icc 1 k).image (· * p) with hAdef
  have hcard : A.card = k := by
    rw [hAdef, Finset.card_image_of_injective _ hinj]
    simp
  have hsub : A ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hi ⊢
    refine ⟨Nat.mul_pos hi.1 hp.pos, ?_⟩
    calc i * p ≤ k * (2 * k ^ 2) := Nat.mul_le_mul hi.2 hle
      _ = 2 * k ^ 3 := by ring
      _ ≤ N := hk
  have hsum : ∑ a ∈ A, a < p ^ 2 := by
    calc ∑ a ∈ A, a ≤ ∑ _a ∈ A, k * p := Finset.sum_le_sum fun a ha => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
            exact Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hi).2
      _ = k ^ 2 * p := by rw [Finset.sum_const, hcard, smul_eq_mul]; ring
      _ < p * p := Nat.mul_lt_mul_of_pos_right hlt hp.pos
      _ = p ^ 2 := by ring
  have hfree : HasNoSquareSubsetSum A := by
    refine hasNoSquareSubsetSum_of_prime_dvd hp (fun a ha => ?_) (fun a ha => ?_) hsum
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact dvd_mul_left p i
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Nat.mul_pos (Finset.mem_Icc.mp hi).1 hp.pos
  calc k = A.card := hcard.symm
    _ ≤ maxNoSquareSubsetSum N := card_le_maxNoSquareSubsetSum hsub hfree

/-- The lower bound of Erdős Problem 587: for all large `N`,
`N^{1/3} / 4 ≤ maxNoSquareSubsetSum N`. -/
theorem eventually_le_maxNoSquareSubsetSum :
    ∀ᶠ N : ℕ in atTop, (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ maxNoSquareSubsetSum N := by
  filter_upwards [eventually_ge_atTop 64] with N hN
  have hx0 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hx3 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  set x : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) with hx
  have hN' : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hx4 : 4 ≤ x := by
    by_contra h
    have h' : x ^ 3 < 4 ^ 3 := pow_lt_pow_left₀ (lt_of_not_ge h) hx0 (by norm_num)
    linarith
  have hk1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have hk2 : x / 2 < ⌊x / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  have hkN : 2 * ⌊x / 2⌋₊ ^ 3 ≤ N := by
    have h3 : (⌊x / 2⌋₊ : ℝ) ^ 3 ≤ (x / 2) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk1 3
    have h4 : (x / 2) ^ 3 = (N : ℝ) / 8 := by rw [div_pow, hx3]; norm_num
    have h5 : (2 * ⌊x / 2⌋₊ ^ 3 : ℝ) ≤ N := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    exact_mod_cast h5
  have hcast : (⌊x / 2⌋₊ : ℝ) ≤ maxNoSquareSubsetSum N := by
    exact_mod_cast le_maxNoSquareSubsetSum hkN
  linarith

open scoped Pointwise

private lemma card_shift (a : ℕ) (S : Finset ℕ) : (a +ᵥ S).card = S.card := by
  simp [Finset.vadd_finset_def, Finset.card_image_of_injOn]

private def edgeCount (S : Finset ℕ) (a : ℕ) := ((a +ᵥ S) \ S).card

private lemma edgeCount_add_le (S : Finset ℕ) (a b : ℕ) :
    edgeCount S (a + b) ≤ edgeCount S a + edgeCount S b := by
  have h : ((a + b) +ᵥ S) \ S ⊆ ((a +ᵥ S) \ S) ∪ (a +ᵥ ((b +ᵥ S) \ S)) := by
    intro n hn
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hn
    obtain ⟨x, hx, rfl⟩ := mem_vadd_finset.mp hs
    rw [add_vadd]
    rw [add_vadd] at hn
    by_cases h : b +ᵥ x ∈ S
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_vadd_finset.mpr ⟨_, h, rfl⟩, hn⟩)
    · exact mem_union_right _ (mem_vadd_finset.mpr ⟨_, mem_sdiff.mpr
        ⟨mem_vadd_finset.mpr ⟨_, hx, rfl⟩, h⟩, rfl⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans_eq (by rw [card_shift]; rfl))

private lemma edgeCount_zero (S : Finset ℕ) : edgeCount S 0 = 0 := by
  have : (0 : ℕ) +ᵥ S = S := by ext; simp [Finset.mem_vadd_finset]
  simp [edgeCount, this]

private lemma edgeCount_sumset {S B : Finset ℕ} {M : ℕ}
    (h : ∀ a ∈ B, M * edgeCount S a ≤ S.card) {k u : ℕ} (hu : u ∈ k • insert 0 B) :
    M * edgeCount S u ≤ k * S.card := by
  induction k generalizing u with
  | zero =>
    rw [zero_nsmul, ← Finset.singleton_zero, mem_singleton] at hu
    simp [hu, edgeCount_zero]
  | succ k ih =>
    rw [succ_nsmul] at hu
    obtain ⟨x, hx, a, ha, rfl⟩ := mem_add.mp hu
    have ha' : M * edgeCount S a ≤ S.card := by
      rcases mem_insert.mp ha with rfl | ha
      · simp [edgeCount_zero]
      · exact h _ ha
    apply (Nat.mul_le_mul_left M (edgeCount_add_le S x a)).trans
    rw [Nat.mul_add, Nat.succ_mul]
    exact Nat.add_le_add (ih hx) ha'

private lemma exists_small_edges {A : Finset ℕ} {M L : ℕ} (hM : 0 < M)
    (hA : A.subsetSum.card < 2 ^ L) :
    ∃ D ⊆ A, D.card ≤ M * L ∧ ∀ a ∈ A \ D, M * edgeCount D.subsetSum a ≤ D.subsetSum.card := by
  by_contra! h
  have grow (D : Finset ℕ) (hD : D ⊆ A) (hcard : D.card + M ≤ M * L) :
      ∃ E ⊆ A, E.card ≤ D.card + M ∧ 2 * D.subsetSum.card ≤ E.subsetSum.card := by
    have step (i : ℕ) (hi : i ≤ M) : ∃ E ⊆ A, D ⊆ E ∧ E.card ≤ D.card + i ∧
        (M + i) * D.subsetSum.card ≤ M * E.subsetSum.card := by
      induction i with
      | zero => exact ⟨D, hD, Subset.refl _, by simp, by simp⟩
      | succ i ih =>
        obtain ⟨E, hE, hDE, hc, he⟩ := ih (by omega)
        obtain ⟨a, ha, hg⟩ := h E hE (by omega)
        obtain ⟨haA, haE⟩ := mem_sdiff.mp ha
        refine ⟨insert a E, insert_subset haA hE, hDE.trans (subset_insert _ _), ?_, ?_⟩
        · rw [card_insert_of_notMem haE]; omega
        have hinc : edgeCount E.subsetSum a + E.subsetSum.card ≤ (insert a E).subsetSum.card := by
          rw [edgeCount, card_sdiff_add_card]
          exact card_le_card (union_subset (vadd_finset_subsetSum_subset_subsetSum_insert haE)
            (subsetSum_mono (subset_insert _ _)))
        have hmono := card_le_card (subsetSum_mono hDE)
        rw [← Nat.add_assoc, Nat.succ_mul]
        exact (Nat.add_le_add he (hmono.trans hg.le)).trans (by
          rw [add_comm, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hinc)
    obtain ⟨E, hE, -, hc, he⟩ := step M le_rfl
    refine ⟨E, hE, hc, (Nat.mul_le_mul_left_iff hM).mp ?_⟩
    rwa [← Nat.mul_assoc, Nat.mul_two]
  have iterate (j : ℕ) (hj : j ≤ L) :
      ∃ D ⊆ A, D.card ≤ M * j ∧ 2 ^ j ≤ D.subsetSum.card := by
    induction j with
    | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨D, hD, hc, hd⟩ := ih (by omega)
      have hm := Nat.mul_le_mul_left M hj
      rw [Nat.mul_succ] at hm
      obtain ⟨E, hE, he, hpow⟩ := grow D hD (by omega)
      refine ⟨E, hE, by rw [Nat.mul_succ]; omega, ?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ hd).trans hpow
  obtain ⟨D, hD, -, hp⟩ := iterate L le_rfl
  exact hA.not_ge (hp.trans (card_le_card (subsetSum_mono hD)))

private lemma large_fibre {S U T : Finset ℕ} (hS : S.Nonempty) (hU : U ⊆ T)
    (hT : ∀ a ∈ S, a +ᵥ U ⊆ T) (hle : 2 * T.card < 3 * U.card) :
    ∃ t ∈ U, S.card < 2 * (S.filter fun a => t ∈ a +ᵥ U).card := by
  have hlower (a : ℕ) (ha : a ∈ S) :
      U.card < 2 * (U.filter fun t => t ∈ a +ᵥ U).card := by
    have h := card_le_card (union_subset hU (hT _ ha))
    have he := card_union_add_card_inter U (a +ᵥ U)
    rw [card_shift] at he
    have heq : (U.filter fun t => t ∈ a +ᵥ U) = U ∩ (a +ᵥ U) := by ext; simp
    rw [heq]
    omega
  have hsum := sum_lt_sum_of_nonempty hS hlower
  have swap : ∑ a ∈ S, (U.filter fun t => t ∈ a +ᵥ U).card =
      ∑ t ∈ U, (S.filter fun a => t ∈ a +ᵥ U).card := by
    simpa only [sum_boole, Nat.cast_id] using
      (sum_comm (s := S) (t := U) (f := fun a t => if t ∈ a +ᵥ U then (1 : ℕ) else 0))
  apply exists_lt_of_sum_lt
  rw [← Finset.mul_sum, swap, sum_const, smul_eq_mul, mul_comm S.card] at hsum
  rwa [sum_const, smul_eq_mul, ← Finset.mul_sum]

private lemma translate_of_small_edges {S U T B : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hS : S.Nonempty) (hU : U ⊆ T) (hT : ∀ a ∈ S, a +ᵥ U ⊆ T)
    (hle : 2 * T.card < 3 * U.card) (hedge : ∀ a ∈ B, 4 * k * edgeCount S a ≤ S.card) :
    ∃ t ∈ U, ∀ u ∈ k • insert 0 B, ∀ v ∈ k • insert 0 B, ∃ w ∈ T, t + u = w + v := by
  obtain ⟨t, ht, hgood⟩ := large_fibre hS hU hT hle
  refine ⟨t, ht, ?_⟩
  intro u hu v hv
  have bound (a : ℕ) (ha : a ∈ k • insert 0 B) : 4 * edgeCount S a ≤ S.card := by
    apply (Nat.mul_le_mul_left_iff hk).mp
    rw [← Nat.mul_assoc, mul_comm k]
    exact edgeCount_sumset hedge ha
  have hbad : ((u +ᵥ S) \ (v +ᵥ S)).card ≤ edgeCount S u + edgeCount S v := by
    have hsub : (u +ᵥ S) \ (v +ᵥ S) ⊆ ((u +ᵥ S) \ S) ∪ (S \ (v +ᵥ S)) := by grind
    refine (card_le_card hsub).trans ((card_union_le _ _).trans_eq ?_)
    rw [card_sdiff_comm (card_shift v S).symm]
    rfl
  let G := S.filter fun a => t ∈ a +ᵥ U
  have hn : ¬ u +ᵥ G ⊆ (u +ᵥ S) \ (v +ᵥ S) := by
    intro h
    have hc := card_le_card h
    rw [card_shift] at hc
    change S.card < 2 * G.card at hgood
    have := bound u hu
    have := bound v hv
    omega
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hn
  obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hx
  obtain ⟨haS, haU⟩ := mem_filter.mp ha
  have hvS : u +ᵥ a ∈ v +ᵥ S := by
    by_contra he
    exact hx' (mem_sdiff.mpr ⟨mem_vadd_finset.mpr ⟨a, haS, rfl⟩, he⟩)
  obtain ⟨b, hb, he⟩ := mem_vadd_finset.mp hvS
  obtain ⟨c, hc, rfl⟩ := mem_vadd_finset.mp haU
  refine ⟨b +ᵥ c, hT _ hb (mem_vadd_finset.mpr ⟨c, hc, rfl⟩), ?_⟩
  change v + b = u + a at he
  change a + c + u = b + c + v
  omega

private lemma exists_symmetric_translate {A : Finset ℕ} {k L : ℕ} (hk : 0 < k)
    (hA : A.subsetSum.card ^ 2 < 2 ^ L) :
    ∃ B ⊆ A, A.card ≤ B.card + 4 * k * L ^ 2 ∧ ∃ t ∈ B.subsetSum,
      ∀ u ∈ k • insert 0 B, ∀ v ∈ k • insert 0 B, ∃ w ∈ A.subsetSum, t + u = w + v := by
  induction L generalizing A with
  | zero =>
    have hpos := card_pos.mpr (subsetSum_nonempty (A := A))
    rw [pow_zero] at hA
    exact absurd (pow_pos hpos 2) (not_lt.mpr (Nat.lt_one_iff.mp hA).le)
  | succ L ih =>
    obtain ⟨D, hD, hc, he⟩ := exists_small_edges (M := 4 * k) (L := L + 1) (by positivity)
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt hA)
    let R := A \ D
    have hR : R ⊆ A := sdiff_subset
    have hcard : R.card + D.card = A.card := card_sdiff_add_card_eq_card hD
    by_cases h : 2 * A.subsetSum.card < 3 * R.subsetSum.card
    · refine ⟨R, hR, ?_, translate_of_small_edges hk subsetSum_nonempty
        (subsetSum_mono hR) ?_ h he⟩
      · have := Nat.mul_le_mul_left (4 * k) (Nat.le_self_pow (by decide : 2 ≠ 0) (L + 1))
        omega
      intro a ha n hn
      obtain ⟨X, hX, rfl⟩ := mem_subsetSum_iff.mp ha
      obtain ⟨m, hm, rfl⟩ := mem_vadd_finset.mp hn
      obtain ⟨Y, hY, rfl⟩ := mem_subsetSum_iff.mp hm
      have hd : Disjoint X Y := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hY hy)).2 (hX hx)
      exact mem_subsetSum_iff.mpr ⟨X ∪ Y, union_subset (hX.trans hD) (hY.trans hR), sum_union hd⟩
    · have hsmall : R.subsetSum.card ^ 2 < 2 ^ L := by
        have hsq := Nat.pow_le_pow_left (le_of_not_gt h) 2
        rw [pow_succ 2 L] at hA
        nlinarith
      obtain ⟨B, hB, hb, t, ht, hs⟩ := ih hsmall
      refine ⟨B, hB.trans hR, ?_, t, ht, ?_⟩
      · nlinarith
      intro u hu v hv
      obtain ⟨w, hw, hw'⟩ := hs u hu v hv
      exact ⟨w, subsetSum_mono hR hw, hw'⟩

private lemma word_le {B : Finset ℕ} {n r x : ℕ} (hB : B ⊆ Icc 1 n)
    (hx : x ∈ r • insert 0 B) : x ≤ r * n := by
  induction r generalizing x with
  | zero => simpa [← Finset.singleton_zero] using hx
  | succ r ih =>
    rw [succ_nsmul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    rw [Nat.succ_mul]
    apply Nat.add_le_add (ih hu)
    rcases mem_insert.mp hv with rfl | hv
    · exact Nat.zero_le _
    · exact (mem_Icc.mp (hB hv)).2

private lemma extend_word {B : Finset ℕ} {n k r x y u : ℕ} (hn : n ∈ B) (hn' : 0 < n)
    (hu : u ∈ r • insert 0 B) (hk : 3 * r ≤ k) (hmod : x + u ≡ y [MOD n])
    (hlo : x + u ≤ y) (hhi : y ≤ x + 2 * r * n) : ∃ w ∈ k • insert 0 B, x + w = y := by
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add hlo).mp hmod
  have hle : j ≤ 2 * r := by
    apply (Nat.mul_le_mul_left_iff hn').mp
    rw [mul_comm n (2 * r)]
    omega
  refine ⟨u + j * n, ?_, by rw [hj, add_assoc, mul_comm n j]⟩
  refine nsmul_subset_nsmul_right (mem_insert_self 0 B) (show r + j ≤ k by omega) ?_
  rw [add_nsmul]
  apply add_mem_add hu
  simpa only [smul_eq_mul] using Finset.nsmul_mem_nsmul (n := j)
    (show n ∈ insert 0 B from mem_insert_of_mem hn)

private lemma lift_words {B : Finset ℕ} {n k r x y : ℕ} (hB : B ⊆ Icc 1 n) (hn : n ∈ B)
    (hk : 3 * r ≤ k) (hxy : x ≤ y) (hy : y ≤ x + r * n)
    (h : ∃ u ∈ r • insert 0 B, ∃ v ∈ r • insert 0 B, x + u ≡ y + v [MOD n]) :
    ∃ u ∈ k • insert 0 B, ∃ v ∈ k • insert 0 B, x + u = y + v := by
  have hn' : 0 < n := (mem_Icc.mp (hB hn)).1
  have hsub : r • insert 0 B ⊆ k • insert 0 B :=
    nsmul_subset_nsmul_right (mem_insert_self _ _) (by omega)
  obtain ⟨u, hu, v, hv, he⟩ := h
  have hu' := word_le hB hu
  have hv' := word_le hB hv
  rcases le_total (x + u) (y + v) with hle | hle
  · obtain ⟨w, hw, hwe⟩ := extend_word hn hn' hu hk he hle (by rw [mul_assoc 2]; omega)
    exact ⟨w, hw, v, hsub hv, hwe⟩
  · obtain ⟨w, hw, hwe⟩ := extend_word hn hn' hv hk he.symm hle (by rw [mul_assoc 2]; omega)
    exact ⟨u, hsub hu, w, hw, hwe.symm⟩

private lemma scale_word {B A : Finset ℕ} {g : ℕ} (h : ∀ x ∈ B, g * x ∈ A)
    {k u : ℕ} (hu : u ∈ k • insert 0 B) : g * u ∈ k • insert 0 A := by
  induction k generalizing u with
  | zero =>
    rw [zero_nsmul, ← Finset.singleton_zero, mem_singleton] at hu
    rw [hu, mul_zero]
    exact zero_mem_nsmul (mem_insert_self _ _)
  | succ k ih =>
    rw [succ_nsmul] at hu ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hu
    rw [mul_add]
    apply add_mem_add (ih hx)
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · exact mem_insert_of_mem (h _ hy)

section Residues

open ZMod

variable {n : ℕ} [NeZero n]

private lemma norm_char (x : ZMod n) : ‖stdAddChar x‖ = 1 := Circle.norm_coe _

private lemma char_bound (x : ZMod n) :
    4 * (x.valMinAbs.natAbs : ℝ) ≤ n * ‖stdAddChar x - 1‖ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let θ : ℝ := 2 * Real.pi * (x.valMinAbs : ℝ) / n
  have hθ : |θ| = 2 * Real.pi * (x.valMinAbs.natAbs : ℝ) / n := by
    simp [θ, abs_div, abs_mul, abs_of_pos Real.pi_pos, Nat.cast_natAbs]
  have ht : |θ| ≤ Real.pi := by
    have h : 2 * x.valMinAbs.natAbs ≤ n := by have := x.natAbs_valMinAbs_le; omega
    rw [hθ, div_le_iff₀ hn]
    have h' : 2 * (x.valMinAbs.natAbs : ℝ) ≤ n := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]
  have hre : (stdAddChar x).re = Real.cos θ := by
    have h : stdAddChar x = Complex.exp (θ * Complex.I) := by
      calc stdAddChar x = stdAddChar (x.valMinAbs : ZMod n) := by rw [coe_valMinAbs]
        _ = _ := by rw [stdAddChar_coe]; congr 1; dsimp [θ]; push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I_re]
  have sqeq : ‖stdAddChar x - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, norm_char]
    simp [hre]; ring
  have hlow : 2 / Real.pi * |θ| ≤ ‖stdAddChar x - 1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sqeq, mul_pow, sq_abs, div_pow]
    have h := Real.cos_le_one_sub_mul_cos_sq ht
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  rw [hθ] at hlow
  have he : 2 / Real.pi * (2 * Real.pi * (x.valMinAbs.natAbs : ℝ) / n) =
      4 * (x.valMinAbs.natAbs : ℝ) / n := by field_simp; ring
  rw [he, div_le_iff₀ hn, mul_comm _ (n : ℝ)] at hlow
  exact hlow

private lemma vanishing_sum {S : Finset (ZMod n)} {x : ZMod n} {d : ℕ} (hx : x ∉ d • S) :
    ∑ h : ZMod n, (∑ y ∈ S, stdAddChar (y * h)) ^ d * stdAddChar (-x * h) = 0 := by
  induction d generalizing x with
  | zero =>
    simp only [zero_nsmul, ← Finset.singleton_zero, mem_singleton] at hx
    simp only [pow_zero, one_mul]
    exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n (neg_ne_zero.mpr hx))
  | succ d ih =>
    simp only [pow_succ, Finset.mul_sum, Finset.sum_mul, mul_assoc,
      ← AddChar.map_add_eq_mul, ← add_mul]
    rw [sum_comm]
    refine sum_eq_zero fun y hy => ?_
    have hxy : x - y ∉ d • S := by
      intro h
      apply hx
      rw [succ_nsmul]
      simpa using add_mem_add h hy
    have he := ih hxy
    rw [neg_sub, sub_eq_add_neg y x] at he
    exact he

private lemma exists_big_char {S : Finset (ZMod n)} (hS : S.Nonempty) {d : ℕ}
    (hd : n < 2 ^ d) (x : ZMod n) (hx : x ∉ d • S) :
    ∃ h : ZMod n, h ≠ 0 ∧ (S.card : ℝ) / 2 ≤ ‖∑ y ∈ S, stdAddChar (y * h)‖ := by
  by_contra! h
  let f (a : ZMod n) := (∑ y ∈ S, stdAddChar (y * a)) ^ d * stdAddChar (-x * a)
  have hzero : ∑ a : ZMod n, f a = 0 := vanishing_sum hx
  have hsplit := sum_erase_add univ f (mem_univ 0)
  rw [hzero] at hsplit
  have hab : ‖∑ a ∈ univ.erase (0 : ZMod n), f a‖ = (S.card : ℝ) ^ d := by
    rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
    simp [f, AddChar.map_zero_eq_one, norm_pow]
  have hu : (univ.erase (0 : ZMod n)).card ≤ n := by simp
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hlt : (S.card : ℝ) ^ d < (S.card : ℝ) ^ d := by
    calc (S.card : ℝ) ^ d = ‖∑ a ∈ univ.erase (0 : ZMod n), f a‖ := hab.symm
      _ ≤ ∑ _a ∈ univ.erase (0 : ZMod n), ((S.card : ℝ) / 2) ^ d := by
        apply norm_sum_le_of_le
        intro a ha
        dsimp [f]
        rw [norm_mul, norm_char, mul_one, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h a (ne_of_mem_erase ha)).le _
      _ < 2 ^ d * ((S.card : ℝ) / 2) ^ d := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hu.trans_lt hd) (by positivity)
      _ = _ := by rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hlt.false

private lemma char_shift_bound (S T : Finset (ZMod n)) (a h : ZMod n)
    (hs : S ⊆ T) (ha : a +ᵥ S ⊆ T) :
    ‖stdAddChar (a * h) - 1‖ * ‖∑ y ∈ S, stdAddChar (y * h)‖ ≤
      2 * ((T.card : ℝ) - S.card) := by
  let f (y : ZMod n) := stdAddChar (y * h)
  have est {U : Finset (ZMod n)} (hu : U ⊆ T) :
      ‖∑ y ∈ T, f y - ∑ y ∈ U, f y‖ ≤ (T.card : ℝ) - U.card := by
    rw [← sum_sdiff_eq_sub hu]
    apply (norm_sum_le _ _).trans
    simp [f, card_sdiff_of_subset hu, Nat.cast_sub (card_le_card hu)]
  have he : (stdAddChar (a * h) - 1) * (∑ y ∈ S, stdAddChar (y * h)) =
      (∑ y ∈ T, f y - ∑ y ∈ S, f y) - (∑ y ∈ T, f y - ∑ y ∈ a +ᵥ S, f y) := by
    rw [sub_sub_sub_cancel_left, sub_mul, one_mul, vadd_finset_def,
      sum_image (by intro i _ j _ he; exact add_left_cancel he), Finset.mul_sum]
    simp [f, add_mul, AddChar.map_add_eq_mul]
  have heq : (a +ᵥ S).card = S.card := by
    rw [vadd_finset_def, card_image_of_injective _ (by intro i j h; exact add_left_cancel h)]
  rw [← norm_mul, he, two_mul]
  apply (norm_sub_le _ _).trans
  exact add_le_add (est hs) (by simpa only [heq] using est ha)

private lemma slow_growth {M d : ℕ} (hM : 0 < M) (hd : n < 2 ^ d)
    (B : Finset (ZMod n)) : ∃ i < M * d,
      (M : ℝ) * (((i + 1) • B).card - ((i • B).card : ℝ)) ≤ (i • B).card := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  let r := 1 + 1 / (M : ℝ)
  have hr : 2 ≤ r ^ M := by
    have h := one_add_mul_le_pow (a := 1 / (M : ℝ)) (by linarith [one_div_pos.mpr hMr]) M
    rw [mul_one_div, div_self hMr.ne'] at h
    exact le_trans (by norm_num) h
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ M * d) : r ^ i ≤ ((i • B).card : ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h' := h i (by omega)
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right (ih (by omega))
        (show 0 ≤ r by unfold r; positivity)).trans ?_
      unfold r
      rw [mul_add, mul_one, mul_one_div]
      exact le_sub_iff_add_le'.mp ((div_le_iff₀ hMr).mpr (by linarith))
  have hbound : ((M * d) • B).card ≤ n := by simpa only [ZMod.card] using
    (card_le_univ ((M * d) • B))
  have hpow := pow_le_pow_left₀ (by norm_num) hr d
  rw [← pow_mul] at hpow
  have : (2 : ℝ) ^ d ≤ n := hpow.trans ((grow _ le_rfl).trans (Nat.cast_le.mpr hbound))
  exact hd.not_ge (by exact_mod_cast this)

private lemma short_character {M d k : ℕ} (hM : 0 < M) (hd : n < 2 ^ d)
    (hk : d * (M * d) ≤ k) {B : Finset (ZMod n)} (hB : 0 ∈ B)
    (x : ZMod n) (hx : x ∉ k • B) :
    ∃ h : ZMod n, h ≠ 0 ∧ ∀ b ∈ B, M * (b * h).valMinAbs.natAbs ≤ n := by
  obtain ⟨i, hi, hslow⟩ := slow_growth hM hd B
  have hxi : x ∉ d • (i • B) := by
    rw [← mul_smul]
    exact fun he => hx (nsmul_subset_nsmul_right hB ((Nat.mul_le_mul_left _ hi.le).trans hk) he)
  have hS : (i • B).Nonempty := ⟨0, zero_mem_nsmul hB⟩
  obtain ⟨h, hh, hbig⟩ := exists_big_char hS hd x hxi
  refine ⟨h, hh, ?_⟩
  intro b hb
  have hsub : b +ᵥ (i • B) ⊆ (i + 1) • B := by
    rw [succ_nsmul', subset_iff]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_vadd_finset.mp hy
    exact add_mem_add hb hz
  have hchar := char_shift_bound (i • B) ((i + 1) • B) b h
    (nsmul_subset_nsmul_right hB (Nat.le_succ i)) hsub
  have hp : (0 : ℝ) < (i • B).card := by exact_mod_cast card_pos.mpr hS
  have hnorm : (M : ℝ) * ‖stdAddChar (b * h) - 1‖ ≤ 4 := by
    apply le_of_mul_le_mul_right _ hp
    have h₁ := mul_le_mul_of_nonneg_left hbig (norm_nonneg (stdAddChar (b * h) - 1))
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hchar) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    linarith only [h₂, hslow]
  have ha := mul_le_mul_of_nonneg_left (char_bound (b * h)) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  have hb' := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have : (M : ℝ) * (b * h).valMinAbs.natAbs ≤ n := by linarith only [ha, hb']
  exact_mod_cast this

end Residues

section Lifts

variable {n : ℕ} {D : Finset (ZMod n × ℤ)} {e : ZMod n × ℤ}

private def Near (D : Finset (ZMod n × ℤ)) (e : ZMod n × ℤ) (s : ℕ)
    (x : ZMod n × ℤ) : Prop := ∃ y ∈ s • (D - D), ∃ j : ℤ, x = y + j • e

private lemma near_stable (h0 : 0 ∈ D) {s : ℕ}
    (hs : ∀ y ∈ (s + 1) • (D - D), Near D e s y) {x : ZMod n × ℤ}
    (hx : x ∈ AddSubgroup.closure (D : Set (ZMod n × ℤ))) : Near D e s x := by
  have step (a : ZMod n × ℤ) (ha : a ∈ D - D) (z : ZMod n × ℤ) (hz : Near D e s z) :
      Near D e s (a + z) := by
    obtain ⟨y, hy, j, rfl⟩ := hz
    have hmem : a + y ∈ (s + 1) • (D - D) := by rw [succ_nsmul']; exact add_mem_add ha hy
    obtain ⟨u, hu, i, hi⟩ := hs _ hmem
    refine ⟨u, hu, i + j, ?_⟩
    rw [← add_assoc, hi, add_smul, add_assoc]
  induction hx using AddSubgroup.closure_induction_left with
  | zero => exact ⟨0, zero_mem_nsmul (by simpa using sub_mem_sub h0 h0), 0, by simp⟩
  | add_left a ha z _ ih => exact step _ (by simpa using sub_mem_sub ha h0) _ ih
  | neg_add_cancel a ha z _ ih => exact step _ (by simpa using sub_mem_sub h0 ha) _ ih

private lemma height_le {s : ℕ} {x : ZMod n × ℤ} {L : ℕ}
    (h : ∀ p ∈ D, p.2.natAbs ≤ L) (hx : x ∈ s • (D - D)) : x.2.natAbs ≤ s * (2 * L) := by
  induction s generalizing x with
  | zero =>
    rw [zero_nsmul, ← Finset.singleton_zero, mem_singleton] at hx
    simp [hx]
  | succ s ih =>
    rw [succ_nsmul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hv
    rw [Nat.succ_mul]
    have h₁ := h a ha
    have h₂ := h b hb
    have h₃ := ih hu
    change (u.2 + (a.2 - b.2)).natAbs ≤ _
    omega

private lemma lift_cast {s : ℕ} {x : ZMod n × ℤ} {h : ZMod n}
    (hc : ∀ p ∈ D, (p.2 : ZMod n) = p.1 * h) (hx : x ∈ s • (D - D)) :
    (x.2 : ZMod n) = x.1 * h := by
  induction s generalizing x with
  | zero =>
    rw [zero_nsmul, ← Finset.singleton_zero, mem_singleton] at hx
    simp [hx]
  | succ s ih =>
    rw [succ_nsmul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hv
    simp only [Prod.snd_add, Prod.snd_sub, Int.cast_add, Int.cast_sub, Prod.fst_add,
      Prod.fst_sub, ih hu, hc _ ha, hc _ hb, add_mul, sub_mul]

private lemma lift_card_le [NeZero n] {r L : ℕ} {h : ZMod n}
    (hc : ∀ p ∈ D, (p.2 : ZMod n) = p.1 * h) (hL : ∀ p ∈ D, p.2.natAbs ≤ L)
    (hsize : 64 * r * L ≤ n) : ((6 * r) • (D - D)).card ≤ n := by
  let T := (6 * r) • (D - D)
  have key (x : ZMod n × ℤ) (hx : x ∈ T) : (x.1 * h).valMinAbs = x.2 := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨(lift_cast hc hx).symm, ?_⟩
    have hbound : 4 * x.2.natAbs ≤ n := by
      apply (Nat.mul_le_mul_left 4 (height_le hL hx)).trans
      nlinarith
    have hn := NeZero.pos n
    constructor <;> omega
  have inj : Set.InjOn Prod.fst (T : Set (ZMod n × ℤ)) := by
    intro x hx y hy he
    exact Prod.ext he ((key x hx).symm.trans (by rw [he, key y hy]))
  change T.card ≤ n
  rw [← card_image_iff.mpr inj]
  simpa only [ZMod.card] using card_le_univ (T.image Prod.fst)

private lemma near_of_collision {i j s t : ℕ} {x y p q : ZMod n × ℤ}
    (h0 : 0 ∈ D) (hi : i < j) (hx : x ∈ (3 * i + 2) • (D - D)) (hp : p ∈ D) (hq : q ∈ D)
    (he : x + p + s • e = y + q + t • e) : Near D e (3 * j + 1) y := by
  have hmem : x + (p - q) ∈ (3 * i + 2 + 1) • (D - D) := by
    rw [succ_nsmul]
    exact add_mem_add hx (sub_mem_sub hp hq)
  refine ⟨_, nsmul_subset_nsmul_right (by simpa using sub_mem_sub h0 h0)
    (show 3 * i + 2 + 1 ≤ 3 * j + 1 by omega) hmem, (s : ℤ) - t, ?_⟩
  rw [sub_smul, natCast_zsmul, natCast_zsmul]
  calc y = y + q + t • e - q - t • e := by abel
    _ = _ := by rw [← he]; abel

private lemma height_separation {p q : ZMod n × ℤ} {s t : ℕ} (he : 0 < e.2.natAbs)
    (hp : p.2.natAbs ≤ e.2.natAbs) (hq : q.2.natAbs ≤ e.2.natAbs)
    (h : p + (3 * s) • e = q + (3 * t) • e) : s = t := by
  have h' := congrArg Prod.snd h
  change p.2 + (3 * s) • e.2 = q.2 + (3 * t) • e.2 at h'
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h'
  have heq : 3 * ((s : ℤ) - t) * e.2 = q.2 - p.2 := by linarith
  have hbound : (3 * ((s : ℤ) - t) * e.2).natAbs ≤ 2 * e.2.natAbs := by rw [heq]; omega
  rw [Int.natAbs_mul] at hbound
  have hle := (Nat.mul_le_mul_right_iff he).mp hbound
  omega

private lemma exists_near [NeZero n] {r : ℕ} {h : ZMod n} (h0 : 0 ∈ D) (he : e ∈ D)
    (he' : 0 < e.2.natAbs) (hL : ∀ p ∈ D, p.2.natAbs ≤ e.2.natAbs)
    (hc : ∀ p ∈ D, (p.2 : ZMod n) = p.1 * h) (hsize : 64 * r * e.2.natAbs ≤ n)
    (hr : n < r * (r * D.card)) {x : ZMod n × ℤ}
    (hx : x ∈ AddSubgroup.closure (D : Set (ZMod n × ℤ))) : Near D e (3 * r) x := by
  have hzero : 0 ∈ D - D := by simpa using sub_mem_sub h0 h0
  by_contra hn
  have hy (i : ℕ) : ∃ y ∈ (3 * i + 2) • (D - D), i < r → ¬ Near D e (3 * i + 1) y := by
    by_cases hi : i < r
    · by_contra! hbad
      obtain ⟨u, hu, t, ht⟩ := near_stable (s := 3 * i + 1) (e := e) h0
        (fun y hy => (hbad y hy).2) hx
      exact hn ⟨u, nsmul_subset_nsmul_right hzero (by omega) hu, t, ht⟩
    · exact ⟨0, zero_mem_nsmul hzero, fun h => (hi h).elim⟩
  choose y hym hyn using hy
  let f (v : ℕ × ℕ × (ZMod n × ℤ)) := y v.1 + v.2.2 + (3 * v.2.1) • e
  have hmap : Set.MapsTo f (↑(range r ×ˢ (range r ×ˢ D))) (↑((6 * r) • (D - D))) := by
    rintro ⟨i, j, p⟩ hv
    simp only [mem_coe, mem_product, mem_range] at hv
    have hp : p ∈ D - D := by simpa using sub_mem_sub hv.2.2 h0
    have heD : e ∈ D - D := by simpa using sub_mem_sub he h0
    refine nsmul_subset_nsmul_right hzero (show 3 * i + 2 + 1 + 3 * j ≤ 6 * r by omega) ?_
    rw [add_nsmul, succ_nsmul]
    exact add_mem_add (add_mem_add (hym i) hp) (Finset.nsmul_mem_nsmul heD)
  have hinj : Set.InjOn f (↑(range r ×ˢ (range r ×ˢ D))) := by
    rintro ⟨i, s, p⟩ hv ⟨j, t, q⟩ hw hEq
    simp only [mem_coe, mem_product, mem_range] at hv hw
    change y i + p + (3 * s) • e = y j + q + (3 * t) • e at hEq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hyn j hw.1 (near_of_collision h0 hij (hym i) hv.2.2 hw.2.2 hEq)).elim
    · rw [add_assoc, add_assoc (y i), add_right_inj] at hEq
      obtain rfl := height_separation he' (hL p hv.2.2) (hL q hw.2.2) hEq
      obtain rfl := add_right_cancel hEq
      rfl
    · exact (hyn i hv.1 (near_of_collision h0 hji (hym j) hw.2.2 hv.2.2 hEq.symm)).elim
  have bound := (card_le_card_of_injOn f hmap hinj).trans (lift_card_le hc hL hsize)
  exact hr.not_ge (by simpa using bound)

private lemma mem_short_ball [NeZero n] {r k : ℕ} {h : ZMod n} (h0 : 0 ∈ D)
    (he : e ∈ D) (he' : 0 < e.2.natAbs) (hL : ∀ p ∈ D, p.2.natAbs ≤ e.2.natAbs)
    (hc : ∀ p ∈ D, (p.2 : ZMod n) = p.1 * h) (hsize : 64 * r * e.2.natAbs ≤ n)
    (hr : n < r * (r * D.card)) (hk : 64 * r ≤ k) {x : ZMod n × ℤ}
    (hx : x ∈ AddSubgroup.closure (D : Set (ZMod n × ℤ)))
    (hxs : x.2.natAbs ≤ k / 32 * e.2.natAbs) : x ∈ (k / 4) • (D - D) := by
  obtain ⟨y, hy, j, hj⟩ := exists_near h0 he he' hL hc hsize hr hx
  have h1 : j * e.2 = x.2 - y.2 := by
    rw [hj]
    change j * e.2 = y.2 + j • e.2 - y.2
    rw [Int.zsmul_eq_mul]; ring
  have h2 := height_le hL hy
  have h3 : j.natAbs ≤ k / 32 + 6 * r := by
    apply (Nat.mul_le_mul_right_iff he').mp
    rw [← Int.natAbs_mul, h1, Nat.add_mul]
    rw [show 3 * r * (2 * e.2.natAbs) = 6 * r * e.2.natAbs by ring] at h2
    omega
  have hjmem : j • e ∈ j.natAbs • (D - D) := by
    rcases j.natAbs_eq with h | h
    · conv_rhs => rw [h, natCast_zsmul]
      exact Finset.nsmul_mem_nsmul (by simpa using sub_mem_sub he h0)
    · conv_rhs => rw [h, neg_smul, natCast_zsmul, ← smul_neg]
      exact Finset.nsmul_mem_nsmul (by simpa using sub_mem_sub h0 he)
  rw [hj]
  refine nsmul_subset_nsmul_right (by simpa using sub_mem_sub h0 h0)
    (show 3 * r + j.natAbs ≤ k / 4 by omega) ?_
  rw [add_nsmul]
  exact add_mem_add hy hjmem

private lemma subgroup_modulus (K : AddSubgroup ℤ) :
    ∃ d : ℕ, ∀ z : ℤ, z ∈ K ↔ (d : ℤ) ∣ z := by
  obtain ⟨j, hj⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one K
  refine ⟨j.natAbs, fun z => ?_⟩
  rw [← hj, Int.zsmul_eq_mul, mul_one, Int.mem_zmultiples_iff, Int.natAbs_dvd]

private lemma first_projection {H : AddSubgroup (ZMod n × ℤ)} {B : Finset ℕ}
    (hB : ∀ b ∈ B, ∃ z : ℤ, ((b : ZMod n), z) ∈ H) (hg : B.gcd id = 1) :
    ∃ z : ℤ, ((1 : ZMod n), z) ∈ H := by
  let K : AddSubgroup ℤ := {
    carrier := {x | ∃ z : ℤ, ((x : ZMod n), z) ∈ H}
    zero_mem' := ⟨0, by rw [Int.cast_zero]; exact H.zero_mem⟩
    add_mem' := by
      rintro x y ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [Int.cast_add]; exact H.add_mem ha hb⟩
    neg_mem' := by
      rintro x ⟨a, ha⟩
      exact ⟨-a, by rw [Int.cast_neg]; exact H.neg_mem ha⟩ }
  obtain ⟨d, hd⟩ := subgroup_modulus K
  have hdg : d ∣ B.gcd id := by
    refine dvd_gcd fun b hb => Int.natCast_dvd_natCast.mp ((hd b).mp ?_)
    change ∃ z : ℤ, (((b : ℤ) : ZMod n), z) ∈ H
    simpa using hB b hb
  rw [hg] at hdg
  have hm := (hd 1).mpr (by simpa using Int.natCast_dvd_natCast.mpr hdg)
  change ∃ z : ℤ, (((1 : ℤ) : ZMod n), z) ∈ H at hm
  simpa using hm

private lemma horizontal_modulus [NeZero n] (H : AddSubgroup (ZMod n × ℤ)) :
    ∃ q : ℕ, 0 < q ∧ q ∣ n ∧ ∀ z : ℤ, ((z : ZMod n), (0 : ℤ)) ∈ H ↔ (q : ℤ) ∣ z := by
  let K : AddSubgroup ℤ := {
    carrier := {x | ((x : ZMod n), (0 : ℤ)) ∈ H}
    zero_mem' := by simp only [Set.mem_ofPred_eq, Int.cast_zero]; exact H.zero_mem
    add_mem' := by
      intro x y hx hy
      change (((x + y : ℤ) : ZMod n), (0 : ℤ)) ∈ H
      rw [Int.cast_add]
      simpa using H.add_mem (show ((x : ZMod n), (0 : ℤ)) ∈ H from hx)
        (show ((y : ZMod n), (0 : ℤ)) ∈ H from hy)
    neg_mem' := by
      intro x hx
      change (((-x : ℤ) : ZMod n), (0 : ℤ)) ∈ H
      simpa using H.neg_mem (show ((x : ZMod n), (0 : ℤ)) ∈ H from hx) }
  obtain ⟨q, hq⟩ := subgroup_modulus K
  have hqn : q ∣ n := by
    refine Int.natCast_dvd_natCast.mp ((hq n).mp ?_)
    change (((n : ℤ) : ZMod n), (0 : ℤ)) ∈ H
    rw [Int.cast_natCast, ZMod.natCast_self]; exact H.zero_mem
  exact ⟨q, Nat.pos_of_dvd_of_pos hqn (NeZero.pos n), hqn, hq⟩

private lemma strip_parameters [NeZero n] {H : AddSubgroup (ZMod n × ℤ)}
    (h1 : ∃ z : ℤ, ((1 : ZMod n), z) ∈ H) (he : e ∈ H) (he' : 0 < e.2.natAbs) :
    ∃ q a d L : ℕ, 0 < q ∧ q ∣ n ∧ a.Coprime q ∧ 0 < d ∧ 0 < L ∧ e.2.natAbs = d * L ∧
      ((a : ZMod n), (d : ℤ)) ∈ H ∧ (∀ p ∈ H, (d : ℤ) ∣ p.2) ∧
      ∀ z : ℤ, ((z : ZMod n), (0 : ℤ)) ∈ H ↔ (q : ℤ) ∣ z := by
  obtain ⟨q, hq, hqn, hker⟩ := horizontal_modulus H
  obtain ⟨d, hd⟩ := subgroup_modulus (H.map (AddMonoidHom.snd (ZMod n) ℤ))
  have hdiv (p : ZMod n × ℤ) (hp : p ∈ H) : (d : ℤ) ∣ p.2 :=
    (hd _).mp ⟨p, hp, rfl⟩
  have hdL : d ∣ e.2.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hdiv _ he))
  have hd' := Nat.pos_of_dvd_of_pos hdL he'
  obtain ⟨L, hL⟩ := hdL
  obtain ⟨⟨u, v⟩, huv, hv⟩ := (hd d).mpr dvd_rfl
  change v = d at hv
  subst v
  let a := u.val
  have ha : ((a : ZMod n), (d : ℤ)) ∈ H := by simpa [a] using huv
  refine ⟨q, a, d, L, hq, hqn, ?_, hd',
    by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hL; omega,
    hL, ha, hdiv, hker⟩
  obtain ⟨z, hz⟩ := h1
  obtain ⟨j, hj⟩ := hdiv _ hz
  change z = (d : ℤ) * j at hj
  have hmul : (q : ℤ) ∣ 1 - j * (a : ℤ) := by
    apply (hker _).mp
    have h := H.sub_mem hz (H.zsmul_mem ha j)
    change ((1 : ZMod n) - j • (a : ZMod n), z - j • (d : ℤ)) ∈ H at h
    simpa [hj, zsmul_eq_mul, mul_comm (d : ℤ) j] using h
  let c := a.gcd q
  have hc : (c : ℤ) ∣ 1 := by
    have hcq : (c : ℤ) ∣ q := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hca : (c : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    simpa using dvd_add (hcq.trans hmul) (dvd_mul_of_dvd_right hca j)
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using hc : (c : ℤ) ∣ (1 : ℕ)))

private lemma strip_card [NeZero n] {H : AddSubgroup (ZMod n × ℤ)} {q d L : ℕ}
    (hd : 0 < d) (hL : 0 < L) (hD : ∀ p ∈ D, p ∈ H)
    (hbound : ∀ p ∈ D, p.2.natAbs ≤ d * L) (hdiv : ∀ p ∈ H, (d : ℤ) ∣ p.2)
    (hker : ∀ z : ℤ, ((z : ZMod n), (0 : ℤ)) ∈ H ↔ (q : ℤ) ∣ z) :
    D.card * q ≤ 3 * L * n := by
  let f (p : (ZMod n × ℤ) × ℕ) :=
    ((p.1.2 / (d : ℤ) + L).toNat, p.1.1 + (p.2 : ZMod n))
  have hy (p : ZMod n × ℤ) (hp : p ∈ D) : (p.2 / (d : ℤ)).natAbs ≤ L := by
    apply (Nat.mul_le_mul_left_iff hd).mp
    have he := congrArg Int.natAbs (Int.mul_ediv_cancel' (hdiv _ (hD _ hp)))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at he
    exact he.le.trans (hbound _ hp)
  have hmap : Set.MapsTo f (↑(D ×ˢ range q)) (↑(range (3 * L) ×ˢ (univ : Finset (ZMod n)))) := by
    rintro ⟨p, j⟩ hp
    have h := hy p (mem_product.mp hp).1
    simp only [f, mem_coe, mem_product, mem_range, mem_univ, and_true]
    omega
  have hinj : Set.InjOn f (↑(D ×ˢ range q)) := by
    rintro ⟨p, i⟩ hp ⟨r, j⟩ hr he
    obtain ⟨hp, hi⟩ := mem_product.mp hp
    obtain ⟨hr, hj⟩ := mem_product.mp hr
    simp only [f, Prod.mk.injEq] at he
    have h2 : p.2 = r.2 := by
      have h₁ := hy p hp
      have h₂ := hy r hr
      have eq : p.2 / (d : ℤ) = r.2 / (d : ℤ) := by omega
      rw [← Int.mul_ediv_cancel' (hdiv _ (hD _ hp)), eq, Int.mul_ediv_cancel' (hdiv _ (hD _ hr))]
    have hji : (q : ℤ) ∣ (j : ℤ) - i := by
      apply (hker _).mp
      have hdiff : (j : ZMod n) - i = p.1 - r.1 := by
        rw [sub_eq_sub_iff_add_eq_add]
        simpa [add_comm, add_left_comm, add_assoc] using he.2.symm
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hdiff]
      have h := H.sub_mem (hD _ hp) (hD _ hr)
      change (p.1 - r.1, p.2 - r.2) ∈ H at h
      rwa [h2, sub_self] at h
    have hcast := (ZMod.intCast_eq_intCast_iff (i : ℤ) j q).mpr (Int.modEq_iff_dvd.mpr hji)
    simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff] at hcast
    obtain rfl := hcast.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
    exact Prod.ext (Prod.ext (add_right_cancel he.2) h2) rfl
  simpa [ZMod.card] using card_le_card_of_injOn f hmap hinj

private lemma project_word {B : Finset ℕ}
    (hD : ∀ p ∈ D, ∃ b ∈ B, (b : ZMod n) = p.1) {s : ℕ} {x : ZMod n × ℤ}
    (hx : x ∈ s • (D - D)) :
    ∃ u ∈ s • insert 0 B, ∃ v ∈ s • insert 0 B, x.1 = (u : ZMod n) - v := by
  induction s generalizing x with
  | zero =>
    rw [zero_nsmul, ← Finset.singleton_zero, mem_singleton] at hx
    exact ⟨0, zero_mem_nsmul (mem_insert_self _ _), 0, zero_mem_nsmul (mem_insert_self _ _),
      by simp [hx]⟩
  | succ s ih =>
    rw [succ_nsmul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨p, hp, r, hr, rfl⟩ := mem_sub.mp hz
    obtain ⟨b, hb, hbp⟩ := hD _ hp
    obtain ⟨c, hc, hcr⟩ := hD _ hr
    obtain ⟨u, hu, v, hv, he⟩ := ih hy
    rw [succ_nsmul]
    refine ⟨u + b, add_mem_add hu (mem_insert_of_mem hb), v + c,
      add_mem_add hv (mem_insert_of_mem hc), ?_⟩
    simp only [Prod.fst_add, Prod.fst_sub, he, Nat.cast_add, hbp, hcr]
    abel

end Lifts

private def InStrip (q a W x y : ℕ) : Prop :=
  ∃ e : ℤ, e.natAbs ≤ W ∧ ((y : ℤ) - x) ≡ e * a [ZMOD (q : ℤ)]

private lemma lift_in_strip {n q a d W x y : ℕ} {H : AddSubgroup (ZMod n × ℤ)}
    (ha : ((a : ZMod n), (d : ℤ)) ∈ H)
    (hker : ∀ z : ℤ, ((z : ZMod n), (0 : ℤ)) ∈ H ↔ (q : ℤ) ∣ z)
    (hx : InStrip q a W x y) :
    ∃ z : ℤ, (((y : ZMod n) - x), z) ∈ H ∧ z.natAbs ≤ W * d := by
  obtain ⟨j, hj, hmod⟩ := hx
  have h := H.add_mem ((hker _).mpr hmod.symm.dvd) (H.zsmul_mem ha j)
  refine ⟨j * d, ?_, by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right _ hj⟩
  change ((((y : ℤ) - x - j * a : ℤ) : ZMod n) + j • (a : ZMod n),
    (0 : ℤ) + j • (d : ℤ)) ∈ H at h
  simpa [zsmul_eq_mul] using h

private lemma lift_injective {n : ℕ} {B : Finset ℕ} (hB : B ⊆ Icc 1 n)
    (f : ℕ → ℤ) : Set.InjOn (fun b : ℕ => ((b : ZMod n), f b)) B := by
  intro x hx y hy he
  have hm := (ZMod.natCast_eq_natCast_iff x y n).mp (congrArg Prod.fst he)
  have step {u v : ℕ} (hu : u ∈ Icc 1 n) (hv : v ∈ Icc 1 n) (hle : u ≤ v)
      (hmod : u ≡ v [MOD n]) : u = v := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add hle).mp hmod
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simpa using hj.symm
    have := Nat.le_mul_of_pos_right n h
    rw [mem_Icc] at hu hv
    omega
  rcases le_total x y with h | h
  · exact step (hB hx) (hB hy) h hm
  · exact (step (hB hy) (hB hx) h hm.symm).symm

private lemma cover_of_character {n k r : ℕ} [NeZero n] {B : Finset ℕ}
    (hB : B ⊆ Icc 1 n) (hn : n ∈ B) (hg : B.gcd id = 1)
    (hr : n < r * (r * B.card)) (hk : 64 * r ≤ k) {h : ZMod n} (hh : h ≠ 0)
    (hshort : ∀ b ∈ B, 64 * r * ((b : ZMod n) * h).valMinAbs.natAbs ≤ n) :
    ∃ q a L : ℕ, 0 < q ∧ q ∣ n ∧ a.Coprime q ∧ 0 < L ∧ B.card * q ≤ 3 * L * n ∧
      ∀ x y : ℕ, InStrip q a (k / 32 * L) x y →
        ∃ u ∈ (k / 4) • insert 0 B, ∃ v ∈ (k / 4) • insert 0 B,
          x + u ≡ y + v [MOD n] := by
  let f (b : ℕ) := ((b : ZMod n) * h).valMinAbs
  let D := B.image fun b : ℕ => ((b : ZMod n), f b)
  let H := AddSubgroup.closure (D : Set (ZMod n × ℤ))
  have hD : ∀ p ∈ D, p ∈ H := fun _ hp => AddSubgroup.subset_closure hp
  have h0 : 0 ∈ D := mem_image.mpr ⟨n, hn, by simp [f]⟩
  have hc : D.card = B.card := card_image_iff.mpr (lift_injective hB f)
  have h1 : ∃ z : ℤ, ((1 : ZMod n), z) ∈ H := first_projection
    (fun b hb => ⟨f b, hD _ (mem_image_of_mem _ hb)⟩) hg
  have hcast : ∀ p ∈ D, (p.2 : ZMod n) = p.1 * h := by
    intro p hp
    obtain ⟨b, _, rfl⟩ := mem_image.mp hp
    exact ZMod.coe_valMinAbs _
  obtain ⟨e, he, hmax⟩ := exists_max_image D (fun p => p.2.natAbs) ⟨_, h0⟩
  have he' : 0 < e.2.natAbs := by
    by_contra! he0
    have hall (p : ZMod n × ℤ) (hp : p ∈ H) : p.1 * h = 0 := by
      induction hp using AddSubgroup.closure_induction with
      | mem p hp =>
        have : p.2 = 0 := by have := hmax p hp; omega
        rw [← hcast p hp, this, Int.cast_zero]
      | zero => simp
      | add _ _ _ _ ih ih' => simp [add_mul, ih, ih']
      | neg _ _ ih => simp [ih]
    obtain ⟨z, hz⟩ := h1
    exact hh (by simpa using hall _ hz)
  obtain ⟨q, a, d, L, hq, hqn, ha, hd, hL, heq, had, hdiv, hker⟩ :=
    strip_parameters h1 (hD _ he) he'
  have hbound (p : ZMod n × ℤ) (hp : p ∈ D) : p.2.natAbs ≤ d * L := (hmax _ hp).trans_eq heq
  refine ⟨q, a, L, hq, hqn, ha, hL, hc ▸ strip_card hd hL hD hbound hdiv hker, ?_⟩
  intro x y hstrip
  obtain ⟨z, hz, hzs⟩ := lift_in_strip had hker hstrip
  have hsize : 64 * r * e.2.natAbs ≤ n := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    exact hshort _ hb
  have hmem := mem_short_ball (k := k) h0 he he' hmax hcast hsize (by rwa [hc]) hk hz
    (by change z.natAbs ≤ _; rwa [heq, mul_comm d L, ← mul_assoc])
  have hproj (p : ZMod n × ℤ) (hp : p ∈ D) : ∃ b ∈ B, (b : ZMod n) = p.1 := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    exact ⟨b, hb, rfl⟩
  obtain ⟨u, hu, v, hv, huv⟩ := project_word hproj hmem
  refine ⟨u, hu, v, hv, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  change (y : ZMod n) - x = u - v at huv
  rw [Nat.cast_add, Nat.cast_add, ← sub_eq_zero]
  linear_combination -huv

private lemma cyclic_cover_finite {n k r d : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Icc 1 n) (hn : n ∈ B) (hg : B.gcd id = 1) (hr : n < r * (r * B.card))
    (hd : n < 2 ^ d) (hk : d * (64 * r * d) ≤ k / 4) (hkr : 64 * r ≤ k) :
    ∃ q a L : ℕ, 0 < q ∧ q ∣ n ∧ a.Coprime q ∧ 0 < L ∧ B.card * q ≤ 3 * L * n ∧
      ∀ x y : ℕ, InStrip q a (k / 32 * L) x y →
        ∃ u ∈ (k / 4) • insert 0 B, ∃ v ∈ (k / 4) • insert 0 B,
          x + u ≡ y + v [MOD n] := by
  have hn' : 0 < n := (mem_Icc.mp (hB hn)).1
  have : NeZero n := ⟨hn'.ne'⟩
  let T := (insert 0 B).image (Nat.castAddMonoidHom (ZMod n))
  have h0 : 0 ∈ T := mem_image.mpr ⟨0, mem_insert_self _ _, map_zero _⟩
  by_cases hfull : ∀ x : ZMod n, x ∈ (k / 4) • T
  · have hcard : B.card ≤ n := by simpa using card_le_card hB
    refine ⟨1, 1, 1, by decide, one_dvd _, by decide, by decide, by omega, ?_⟩
    intro x y _
    have hmem := hfull ((y : ZMod n) - x)
    unfold T at hmem
    rw [← image_nsmul] at hmem
    obtain ⟨u, hu, he⟩ := mem_image.mp hmem
    refine ⟨u, hu, 0, zero_mem_nsmul (mem_insert_self _ _),
      (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    change (u : ZMod n) = y - x at he
    rw [add_zero, Nat.cast_add, he, add_sub_cancel]
  · push Not at hfull
    obtain ⟨x, hx⟩ := hfull
    have hr' : 0 < r := Nat.pos_of_ne_zero (by intro he; simp [he] at hr)
    obtain ⟨h, hh, hshort⟩ := short_character (by positivity) hd hk h0 x hx
    exact cover_of_character hB hn hg hr hkr hh (fun b hb => hshort _
      (mem_image_of_mem (Nat.castAddMonoidHom (ZMod n)) (mem_insert_of_mem hb)))

private lemma log_budget {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, 0 < k ∧
      (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C ≤ k ∧
      ((k * (1 + 4 * (6 * (Nat.log 2 N + 1)) ^ 2) : ℕ) : ℝ) ≤
        K * (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ (C + 2) := by
  let c := 6 * (1 / Real.log 2 + 1)
  refine ⟨2 * (1 + 4 * c ^ 2), ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hlog, eventually_ge_atTop 1] with N hlog hN
  have hx : 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  let x := (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hx (Real.one_le_rpow hlog hC)
  have hceil := Nat.le_ceil x
  have hk : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hx1)
  refine ⟨⌈x⌉₊, hk, hceil, ?_⟩
  have hk' : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx1)]
  have hL : 6 * ((Nat.log 2 N : ℝ) + 1) ≤ c * Real.log N := by
    have h := Real.natLog_le_logb N 2
    rw [Real.logb, Nat.cast_ofNat, div_eq_mul_inv] at h
    dsimp [c]
    rw [one_div]
    linarith
  have hL' : 1 + 4 * (6 * ((Nat.log 2 N : ℝ) + 1)) ^ 2 ≤
      (1 + 4 * c ^ 2) * Real.log N ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hL 2, show 1 ≤ Real.log N ^ 2 from one_le_pow₀ hlog]
  push_cast
  refine (mul_le_mul hk' hL' (by positivity) (by linarith)).trans_eq ?_
  rw [Real.rpow_add (by linarith : 0 < Real.log N), Real.rpow_two]
  dsimp [x]
  ring

private lemma cyclic_strip_cover :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C ≤ k →
      ∀ n ≤ N, ∀ B ⊆ Icc 1 n, n ∈ B → B.gcd id = 1 → k ≤ B.card →
        ∃ q a L : ℕ, 0 < q ∧ q ∣ n ∧ a.Coprime q ∧ 0 < L ∧ B.card * q ≤ 3 * L * n ∧
          ∀ x y : ℕ, InStrip q a (k / 32 * L) x y →
            ∃ u ∈ (k / 4) • insert 0 B, ∃ v ∈ (k / 4) • insert 0 B,
              x + u ≡ y + v [MOD n] := by
  obtain ⟨K, hK⟩ := log_budget (C := 0) le_rfl
  refine ⟨3, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 2 * K ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hK, hlog] with N hN hlog k hk n hn B hB hnB hg hcard
  obtain ⟨r, hr, hroot, hbound⟩ := hN
  rw [Real.rpow_zero, mul_one] at hroot
  have hcub : N ≤ r ^ 3 := by
    have hexp : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    have h := pow_le_pow_left₀ (by positivity) hroot 3
    rw [hexp] at h
    exact_mod_cast h
  let d := Nat.log 2 N + 1
  have hbudget : 2 * (r * (1 + 4 * (6 * d) ^ 2)) ≤ k := by
    have h : 2 * ((r * (1 + 4 * (6 * d) ^ 2) : ℕ) : ℝ) ≤ k := by
      refine (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)).trans (le_trans ?_ hk)
      have hpow : Real.log N ^ (3 : ℝ) = Real.log N ^ (3 : ℕ) := by
        simp
      rw [zero_add, Real.rpow_two, hpow]
      have h := mul_le_mul_of_nonneg_right hlog
        (show 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ 2 by positivity)
      linarith only [h]
    exact_mod_cast h
  have hd : 1 ≤ d := Nat.le_add_left _ _
  have hrk : 64 * r ≤ k := by nlinarith [Nat.mul_le_mul_left r (one_le_pow₀ hd (n := 2))]
  have hrm : r < B.card := by omega
  refine cyclic_cover_finite (r := r) (d := d) hB hnB hg ?_
    (hn.trans_lt (Nat.lt_pow_succ_log_self (by decide) N)) ?_ hrk
  · refine (hn.trans hcub).trans_lt ?_
    rw [show r ^ 3 = r * (r * r) by ring]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hrm hr) hr
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    nlinarith

private lemma full_strip {q a W : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (hw : q ≤ W) (x y : ℕ) : InStrip q a W x y := by
  have : NeZero q := ⟨hq.ne'⟩
  let e := ((y : ZMod q) - x) * (a : ZMod q)⁻¹
  refine ⟨e.valMinAbs, e.natAbs_valMinAbs_le.trans ((Nat.div_le_self _ _).trans hw), ?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
    ZMod.coe_valMinAbs]
  unfold e
  rw [mul_assoc, mul_comm _ (a : ZMod q), ZMod.coe_mul_inv_eq_one a ha, mul_one]

private lemma root_interval {m n k g x X : ℕ} (hg : 0 < g) (hm : k ≤ m)
    (hk : 64 ≤ k) (hx : x ≤ m * n) (hX : 1024 * g * m * X ^ 2 ≤ k ^ 2 * n) :
    ∃ s : ℕ, ∀ z : ℕ, s < z → z ≤ s + X → x ≤ g * z ^ 2 ∧ g * z ^ 2 ≤ x + k / 4 * n := by
  let s := Nat.sqrt (x / g)
  have hlo : g * s ^ 2 ≤ x := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le hg, sq]; exact Nat.sqrt_le _
  have hi : x < g * (s + 1) ^ 2 := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hg]; exact Nat.lt_succ_sqrt' _
  have hs : 32 * g * s * X ≤ k * n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc (32 * g * s * X) ^ 2 = 1024 * g * X ^ 2 * (g * s ^ 2) := by ring
      _ ≤ 1024 * g * X ^ 2 * (m * n) := Nat.mul_le_mul_left _ (hlo.trans hx)
      _ = 1024 * g * m * X ^ 2 * n := by ring
      _ ≤ k ^ 2 * n * n := Nat.mul_le_mul_right n hX
      _ = _ := by ring
  have hq : 1024 * g * X ^ 2 ≤ k * n := by
    apply (Nat.mul_le_mul_left_iff (show 0 < k by omega)).mp
    calc k * (1024 * g * X ^ 2) = 1024 * g * k * X ^ 2 := by ring
      _ ≤ 1024 * g * m * X ^ 2 := by gcongr
      _ ≤ k ^ 2 * n := hX
      _ = _ := by ring
  have hkn : k * n ≤ 8 * (k / 4) * n := Nat.mul_le_mul_right _ (by omega)
  refine ⟨s, fun z hz hz' => ⟨hi.le.trans (Nat.mul_le_mul_left g (Nat.pow_le_pow_left hz 2)), ?_⟩⟩
  exact (Nat.mul_le_mul_left g (Nat.pow_le_pow_left hz' 2)).trans
    (by linarith only [hs, hq, hkn, hlo, Nat.zero_le (k * n)])

private def rootFactor (N : ℕ) := 2 + 4 * (6 * (Nat.log 2 N + 1)) ^ 2

private lemma root_middle {m n k g x X F : ℕ} (hg : 0 < g) (hm : k ≤ m)
    (hk : 64 ≤ k) (hx : x ≤ m * n) (hf : m ≤ k * F) (hxp : 0 < X)
    (hX : 4096 * g * m * X ^ 2 ≤ k ^ 2 * n) :
    ∃ Y s : ℕ, X ≤ Y ∧ Y ≤ s ∧ s ≤ (256 * F + 1) * Y ∧
      ∀ z : ℕ, s < z → z ≤ s + Y → x ≤ g * z ^ 2 ∧ g * z ^ 2 ≤ x + k / 4 * n := by
  let D := 4096 * g * m
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hd : 0 < D := by unfold D; positivity
  let Y := Nat.sqrt (k ^ 2 * n / D)
  have hxy : X ≤ Y := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm, ← sq]; exact hX))
  have hy : 0 < Y := hxp.trans_le hxy
  have hy2 : D * Y ^ 2 ≤ k ^ 2 * n := by
    rw [mul_comm, sq]; exact (Nat.le_div_iff_mul_le hd).mp (Nat.le_sqrt.mp le_rfl)
  have hy3 : k ^ 2 * n < D * (Y + 1) ^ 2 := by
    rw [mul_comm D]; exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  have hy4 : 1024 * g * m * (2 * Y) ^ 2 ≤ k ^ 2 * n := by unfold D at hy2; linarith only [hy2]
  obtain ⟨s, hs⟩ := root_interval hg hm hk hx hy4
  have hs1 := (hs (s + 1) (by omega) (by omega)).2
  have hs2 : g * s ^ 2 ≤ 2 * m * n := by
    have hkn := Nat.mul_le_mul_right n (show k / 4 ≤ m by omega)
    have h1 := Nat.mul_le_mul_left g (Nat.pow_le_pow_left (show s ≤ s + 1 by omega) 2)
    linarith only [hs1, hkn, h1, hx]
  have hys : s ≤ 256 * F * Y := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply (Nat.mul_le_mul_left_iff (show 0 < g * k ^ 2 by positivity)).mp
    have h1 : k ^ 2 * n ≤ D * (2 * Y) ^ 2 := hy3.le.trans (by gcongr; omega)
    have h2 := Nat.mul_le_mul_left (2 * m) h1
    have h3 := Nat.mul_le_mul_right (32768 * g * Y ^ 2) (Nat.pow_le_pow_left hf 2)
    unfold D at h2
    linarith only [Nat.mul_le_mul_left (k ^ 2) hs2, h2, h3, Nat.zero_le (g * k ^ 2 * F ^ 2 * Y ^ 2)]
  exact ⟨Y, s + Y, hxy, by omega, by rw [add_mul, one_mul]; omega,
    fun z hz hz' => hs z (by omega) (by omega)⟩

private lemma recurrence_parameters {P H n m g k q : ℕ} (hg : 0 < g) (hk : 64 ≤ k)
    (hm : k ≤ m) (hn : m ≤ n) (hp : 1 ≤ P) (hH : 1 ≤ H)
    (hsmall : 1073741824 * P * (g * n) ≤ k ^ 3) (h₁ : H * k ≤ 256 * q)
    (h₂ : H * k * m ≤ 768 * n) (hqn : q ≤ n) :
    P * H ^ 2 * g ≤ q ∧ ∃ X : ℕ, P * H ^ 2 ≤ X ∧ P * H * q ≤ X ^ 2 ∧
      4096 * g * m * X ^ 2 ≤ k ^ 2 * n := by
  have hkp : 0 < k := by omega
  have hp₁ : 1048576 * P * H * g * m ≤ k ^ 2 := by
    apply (Nat.mul_le_mul_left_iff hkp).mp
    calc k * (1048576 * P * H * g * m) = (1048576 * P * g) * (H * k * m) := by ring
      _ ≤ (1048576 * P * g) * (768 * n) := Nat.mul_le_mul_left _ h₂
      _ ≤ 1073741824 * P * (g * n) := by linarith only [Nat.zero_le (P * g * n)]
      _ ≤ k ^ 3 := hsmall
      _ = _ := by ring
  have hp₂ : 1048576 * P * H * g ≤ k := by
    apply (Nat.mul_le_mul_right_iff hkp).mp
    exact ((Nat.mul_le_mul_left _ hm).trans hp₁).trans_eq (sq k)
  have hp₃ : 1048576 * P * H ≤ k :=
    (Nat.le_mul_of_pos_right _ hg).trans hp₂
  have hp₄ : H * k * k ≤ 768 * n := (Nat.mul_le_mul_left _ hm).trans h₂
  have hQ : P * H ^ 2 * g ≤ q := by
    have h := Nat.mul_le_mul_right H hp₂
    nlinarith only [h, h₁, Nat.zero_le q]
  have hH3 : P * H ^ 3 ≤ n := by
    have h := Nat.mul_le_mul_right (H * H) hp₃
    have h' : H ≤ k := by nlinarith [Nat.mul_le_mul_right H hp]
    have h'' := Nat.mul_le_mul_left (H * k) h'
    nlinarith only [h, h'', hp₄, Nat.zero_le n]
  have hn' : 0 < n := by omega
  let M := P * H * n
  have hM : 0 < M := by unfold M; positivity
  let X := Nat.sqrt M + 1
  have hX : M ≤ X ^ 2 := (Nat.lt_succ_sqrt' M).le
  have hXX : X ^ 2 ≤ 4 * M := by
    have hsq := Nat.sqrt_le M
    have hpos : 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr hM
    unfold X
    nlinarith
  refine ⟨hQ, X, ?_, ?_, ?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc (P * H ^ 2) ^ 2 = P * H * (P * H ^ 3) := by ring
      _ ≤ M := Nat.mul_le_mul_left _ hH3
      _ ≤ _ := hX
  · exact (Nat.mul_le_mul_left _ hqn).trans hX
  · calc 4096 * g * m * X ^ 2 ≤ 4096 * g * m * (4 * M) := Nat.mul_le_mul_left _ hXX
      _ ≤ k ^ 2 * n := by
        unfold M
        nlinarith only [Nat.mul_le_mul_right n hp₁, Nat.zero_le (k ^ 2 * n)]

section Discrepancy

open ZMod
open scoped ComplexConjugate

variable {Q : ℕ} [NeZero Q]

private noncomputable def kernelSum (t : ZMod Q) (m : ℕ) : ℂ :=
  ∑ i ∈ range m, stdAddChar t ^ i

private noncomputable def bias (S : Finset ℕ) (t : ℕ → ZMod Q) (H : ℕ) : ℝ :=
  ∑ h ∈ (Icc (-(2 * (H : ℤ))) (2 * (H : ℤ))).erase 0,
    ‖∑ z ∈ S, stdAddChar (h • t z)‖

private lemma kernelSum_bound {t : ZMod Q} {H : ℕ} (ht : Q < H * t.valMinAbs.natAbs)
    (m : ℕ) : ‖kernelSum t m‖ ≤ (H : ℝ) / 2 := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hr : (Q : ℝ) < H * (t.valMinAbs.natAbs : ℝ) := by exact_mod_cast ht
  have h₁ := char_bound t
  have h₂ : 4 ≤ H * ‖stdAddChar t - 1‖ := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hr, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
  have h₃ : ‖kernelSum t m‖ * ‖stdAddChar t - 1‖ ≤ 2 := by
    rw [← norm_mul, kernelSum, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_char, one_pow, norm_one]
    norm_num
  linarith only [mul_le_mul_of_nonneg_left h₂ (norm_nonneg (kernelSum t m)),
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg H : (0 : ℝ) ≤ H)]

private lemma kernelSum_error (S : Finset ℕ) (t : ℕ → ZMod Q) {j K H : ℕ}
    (hj : j < K) (hk : K ≤ 2 * H) :
    ‖(∑ z ∈ S, stdAddChar (t z) ^ j * conj (kernelSum (t z) K)) - S.card‖ ≤ bias S t H := by
  let f (h : ℤ) := ∑ z ∈ S, stdAddChar (h • t z)
  let g (i : ℕ) := (j : ℤ) - i
  have eq : (∑ z ∈ S, stdAddChar (t z) ^ j * conj (kernelSum (t z) K)) =
      ∑ i ∈ range K, f (g i) := by
    simp only [kernelSum, map_sum, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
    simp only [g, sub_eq_add_neg, add_smul, neg_smul, natCast_zsmul,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, AddChar.map_nsmul_eq_pow]
  have diag : f (g j) = S.card := by simp [f, g, AddChar.map_zero_eq_one]
  have hs : ((range K).erase j).image g ⊆ (Icc (-(2 * (H : ℤ))) (2 * (H : ℤ))).erase 0 := by
    intro h hh
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hh
    simp only [mem_erase, mem_range, mem_Icc, g] at hi ⊢
    omega
  rw [eq, ← sum_erase_add (range K) (fun i => f (g i)) (mem_range.mpr hj), diag,
    add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  have hinj : Function.Injective g := by intro a b he; unfold g at he; omega
  rw [← sum_image (f := fun h => ‖f h‖) hinj.injOn]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)

private lemma kernelSum_moment (S : Finset ℕ) (t : ℕ → ZMod Q) (H : ℕ) {B : ℝ}
    (herror : ∀ j K : ℕ, j < K → K ≤ 2 * H →
      ‖(∑ z ∈ S, stdAddChar (t z) ^ j * conj (kernelSum (t z) K)) - S.card‖ ≤ B) :
    (∑ z ∈ S, ‖kernelSum (t z) H‖ ^ 2) ≤ H * ((S.card : ℝ) + B) := by
  let f (i : ℕ) := ∑ z ∈ S, stdAddChar (t z) ^ i * conj (kernelSum (t z) H)
  have heq : (∑ i ∈ range H, f i) = ((∑ z ∈ S, ‖kernelSum (t z) H‖ ^ 2 : ℝ) : ℂ) := by
    unfold f
    rw [sum_comm, Complex.ofReal_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, ← kernelSum, Complex.mul_conj', Complex.ofReal_pow]
  have bound (i : ℕ) (hi : i ∈ range H) : ‖f i‖ ≤ (S.card : ℝ) + B := by
    have h := (norm_sub_norm_le (f i) (S.card : ℂ)).trans
      (herror _ _ (mem_range.mp hi) (show H ≤ 2 * H by omega))
    rw [Complex.norm_natCast] at h
    linarith
  have h := norm_sum_le_of_le _ bound
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity), sum_const, card_range,
    nsmul_eq_mul] at h
  exact h

private lemma kernelSum_cubic (S : Finset ℕ) (t : ℕ → ZMod Q) (H : ℕ) {B : ℝ}
    (herror : ∀ j K : ℕ, j < K → K ≤ 2 * H →
      ‖(∑ z ∈ S, stdAddChar (t z) ^ j * conj (kernelSum (t z) K)) - S.card‖ ≤ B) :
    (H : ℝ) ^ 2 * ((S.card : ℝ) - B) ≤
      ‖∑ z ∈ S, kernelSum (t z) H ^ 2 * conj (kernelSum (t z) (2 * H))‖ := by
  let f (i j : ℕ) := ∑ z ∈ S, stdAddChar (t z) ^ (i + j) * conj (kernelSum (t z) (2 * H))
  have heq : (∑ i ∈ range H, ∑ j ∈ range H, f i j) =
      ∑ z ∈ S, kernelSum (t z) H ^ 2 * conj (kernelSum (t z) (2 * H)) := by
    unfold f
    simp_rw [sum_comm (s := range H) (t := S)]
    refine sum_congr rfl fun z _ => ?_
    simp only [← Finset.sum_mul, pow_add, ← Finset.mul_sum, kernelSum, sq]
  have bound (i : ℕ) (hi : i ∈ range H) :
      ‖∑ j ∈ range H, (f i j - S.card)‖ ≤ H * B := by
    have hn (j : ℕ) (hj : j ∈ range H) : ‖f i j - S.card‖ ≤ B := by
      rw [mem_range] at hi hj
      exact herror _ _ (show i + j < 2 * H by omega) le_rfl
    simpa only [sum_const, card_range, nsmul_eq_mul] using norm_sum_le_of_le _ hn
  have h := norm_sum_le_of_le _ bound
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, heq] at h
  rw [norm_sub_rev] at h
  have h' := (norm_sub_norm_le _ _).trans h
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h'
  linarith only [h']

private lemma large_error_of_miss {S : Finset ℕ} {t : ℕ → ZMod Q} {H : ℕ} (hH : 0 < H)
    (h : ∀ z ∈ S, Q < H * (t z).valMinAbs.natAbs) {B : ℝ}
    (herror : ∀ j K : ℕ, j < K → K ≤ 2 * H →
      ‖(∑ z ∈ S, stdAddChar (t z) ^ j * conj (kernelSum (t z) K)) - S.card‖ ≤ B) :
    (S.card : ℝ) ≤ 3 * B := by
  have hu : ‖∑ z ∈ S, kernelSum (t z) H ^ 2 * conj (kernelSum (t z) (2 * H))‖ ≤
      (H : ℝ) / 2 * ∑ z ∈ S, ‖kernelSum (t z) H‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun z hz => ?_
    rw [norm_mul, Complex.norm_conj, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (kernelSum_bound (h z hz) _) (sq_nonneg _)
  have h' := ((kernelSum_cubic S t H herror).trans hu).trans
    (mul_le_mul_of_nonneg_left (kernelSum_moment S t H herror) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (H : ℝ) ^ 2 by positivity)
  linarith only [h']

private lemma large_bias_of_miss {S : Finset ℕ} {t : ℕ → ZMod Q} {H : ℕ} (hH : 0 < H)
    (h : ∀ z ∈ S, Q < H * (t z).valMinAbs.natAbs) : (S.card : ℝ) ≤ 3 * bias S t H := by
  exact large_error_of_miss hH h (fun _ _ hj hk => kernelSum_error S t hj hk)

private lemma signed_kernel {S : Finset ℕ} {t : ℕ → ZMod Q} {H : ℕ} {B : ℝ}
    (hb : ∀ K ≤ 2 * H, ‖∑ h ∈ Icc 1 K, ∑ z ∈ S, stdAddChar (t z) ^ h‖ ≤ B)
    {j K : ℕ} (hj : j < K) (hk : K ≤ 2 * H) :
    ‖(∑ z ∈ S, stdAddChar (t z) ^ j * conj (kernelSum (t z) K)) - S.card‖ ≤ 2 * B := by
  let f (i : ℕ) := ∑ z ∈ S, stdAddChar (t z) ^ j * conj (stdAddChar (t z) ^ i)
  let g (h : ℕ) := ∑ z ∈ S, stdAddChar (t z) ^ h
  have heq : (∑ z ∈ S, stdAddChar (t z) ^ j * conj (kernelSum (t z) K)) = ∑ i ∈ range K, f i := by
    simp only [kernelSum, map_sum, Finset.mul_sum]; exact sum_comm
  have hdiag : f j = S.card := by
    simp only [f, Complex.mul_conj', norm_pow, norm_char, one_pow]; simp
  have hl : ∑ i ∈ range j, f i = ∑ h ∈ Icc 1 j, g h := by
    apply sum_bij' (fun i _ => j-i) (fun h _ => j-h)
    · simp only [mem_range, mem_Icc]; intros; omega
    · simp only [mem_range, mem_Icc]; intros; omega
    · simp only [mem_range]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · intro i hi
      refine sum_congr rfl fun z _ => ?_
      have he : j-i+i=j := Nat.sub_add_cancel (mem_range.mp hi).le
      have hpow := congrArg (fun a => stdAddChar (t z) ^ a) he
      rw [← hpow, pow_add, mul_assoc, Complex.mul_conj', norm_pow, norm_char]
      simp
  have hr : ∑ i ∈ Ico (j+1) K, f i = conj (∑ h ∈ Icc 1 (K-1-j), g h) := by
    rw [map_sum]
    apply sum_bij' (fun i _ => i-j) (fun h _ => h+j)
    · simp only [mem_Ico, mem_Icc]; intros; omega
    · simp only [mem_Ico, mem_Icc]; intros; omega
    · simp only [mem_Ico]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · intro i hi
      unfold g; rw [map_sum]
      refine sum_congr rfl fun z _ => ?_
      have he : i-j+j=i := Nat.sub_add_cancel (by have := mem_Ico.mp hi; omega)
      have hpow := congrArg (fun a => stdAddChar (t z) ^ a) he
      rw [← hpow, pow_add, map_mul, mul_left_comm, Complex.mul_conj', norm_pow, norm_char]
      simp
  rw [heq, ← sum_range_add_sum_Ico f hj, sum_range_succ, hl,hr,hdiag, add_right_comm,
    add_sub_cancel_right,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb _ (by omega))
    ((Complex.norm_conj _).le.trans (hb _ (by omega))))

private lemma signed_bias_of_miss {S : Finset ℕ} {t : ℕ → ZMod Q} {H : ℕ} {B : ℝ}
    (hH : 0 < H) (h : ∀ z ∈ S, Q < H * (t z).valMinAbs.natAbs)
    (hb : ∀ K ≤ 2 * H, ‖∑ h ∈ Icc 1 K, ∑ z ∈ S, stdAddChar (t z) ^ h‖ ≤ B) :
    (S.card : ℝ) ≤ 6 * B := by
  have hu := large_error_of_miss hH h (B := 2*B) (fun _ _ hj hk => signed_kernel hb hj hk)
  linarith

private lemma bias_sub_const (S : Finset ℕ) (t : ℕ → ZMod Q) (b : ZMod Q) (H : ℕ) :
    bias S (fun z => t z - b) H = bias S t H := by
  refine sum_congr rfl fun h _ => ?_
  simp only [sub_eq_add_neg, smul_add, AddChar.map_add_eq_mul,
    ← Finset.sum_mul, norm_mul, norm_char, mul_one]

private lemma mul_fiber_bound {R c : ℕ} (hr : R ≤ Q) (hc : 0 < c) (y : ZMod Q) :
    ((range R).filter fun j => ((c * j : ℕ) : ZMod Q) = y).card ≤ c := by
  let S := (range R).filter fun j => ((c * j : ℕ) : ZMod Q) = y
  have hmap : Set.MapsTo (fun j : ℕ => c * j / Q) (↑S) (↑(range c)) := by
    intro j hj
    have hj' := (mem_range.mp (mem_filter.mp hj).1).trans_le hr
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos Q)).mpr
      (Nat.mul_lt_mul_of_pos_left hj' hc))
  have hinj : Set.InjOn (fun j : ℕ => c * j / Q) (↑S) := by
    intro i hi j hj he
    have heq := (ZMod.natCast_eq_natCast_iff (c * i) (c * j) Q).mp
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    exact Nat.eq_of_mul_eq_mul_left hc ((Nat.modEq_iff_eq_of_div_eq he).mp heq)
  exact (card_le_card_of_injOn _ hmap hinj).trans_eq (card_range c)

private lemma quadratic_pair_sum (c : ZMod Q) (j k : ℕ)
    (hne : 2 * c * j ≠ 2 * c * (k : ZMod Q)) :
    ∑ x : ZMod Q, stdAddChar (c * (x + (j : ZMod Q)) ^ 2) *
      conj (stdAddChar (c * (x + (k : ZMod Q)) ^ 2)) = 0 := by
  let D := 2 * c * j - 2 * c * k
  let B := c * ((j : ZMod Q) ^ 2 - (k : ZMod Q) ^ 2)
  have hD : D ≠ 0 := sub_ne_zero.mpr hne
  have hsum : ∑ x : ZMod Q, stdAddChar (D * x) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar Q hD)
  calc _ = ∑ x : ZMod Q, stdAddChar (D * x) * stdAddChar B := by
        refine sum_congr rfl fun x _ => ?_
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1; unfold D B; ring
    _ = 0 := by rw [← sum_mul, hsum, zero_mul]

private lemma quadratic_shift_moment {R : ℕ} (hr : R ≤ Q) {a : ZMod Q} (ha : IsUnit a)
    {h : ℤ} (hh : h ≠ 0) :
    (∑ x : ZMod Q, ‖∑ j ∈ range R, stdAddChar ((h : ZMod Q) * a * (x + (j : ZMod Q)) ^ 2)‖ ^ 2) ≤
      R * ((2 * (h.natAbs : ℝ)) * Q) := by
  let c := (h : ZMod Q) * a
  let u (x : ZMod Q) (j : ℕ) := stdAddChar (c * (x + (j : ZMod Q)) ^ 2)
  let v (j k : ℕ) := ∑ x : ZMod Q, u x j * conj (u x k)
  have heq : ((∑ x : ZMod Q, ‖∑ j ∈ range R, u x j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range R, ∑ k ∈ range R, v j k := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      Finset.sum_mul, Finset.mul_sum, v]
    rw [sum_comm, sum_comm (s := range R) (t := range R)]
    exact sum_congr rfl fun _ _ => sum_comm
  have hbound (j : ℕ) (_hj : j ∈ range R) :
      ‖∑ k ∈ range R, v j k‖ ≤ (2 * (h.natAbs : ℝ)) * Q := by
    let M := 2 * h.natAbs
    let S := (range R).filter fun k => ((M * k : ℕ) : ZMod Q) = ((M * j : ℕ) : ZMod Q)
    have hsub : S ⊆ range R := filter_subset _ _
    have hzero : ∑ k ∈ S, v j k = ∑ k ∈ range R, v j k := by
      refine sum_subset hsub fun k hk hkn => quadratic_pair_sum c j k (fun he => ?_)
      apply hkn
      refine mem_filter.mpr ⟨hk, ?_⟩
      have hv : (h : ZMod Q) * (2 * (k : ZMod Q)) = h * (2 * (j : ZMod Q)) := by
        apply ha.mul_left_cancel
        unfold c at he
        linear_combination -he
      simp only [M, Nat.cast_mul, Nat.cast_ofNat]
      rcases h.natAbs_eq with hpos | hneg
      · rw [← Int.cast_natCast, ← hpos]; linear_combination hv
      · have hn : (h.natAbs : ℤ) = -h := by omega
        rw [← Int.cast_natCast, hn, Int.cast_neg]
        linear_combination -hv
    rw [← hzero]
    have hk (k : ℕ) (_ : k ∈ S) : ‖v j k‖ ≤ (Q : ℝ) := by
      unfold v u
      apply (norm_sum_le _ _).trans
      simp [ZMod.card]
    have hm : S.card ≤ M := mul_fiber_bound hr (by unfold M; omega) _
    have hb := norm_sum_le_of_le S hk
    rw [sum_const, nsmul_eq_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))
  have hfinal := norm_sum_le_of_le (range R) hbound
  rw [← heq, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    sum_const, nsmul_eq_mul, card_range] at hfinal
  exact hfinal

private lemma quadratic_short_of_miss {a b : ZMod Q} (ha : IsUnit a) {s X H : ℕ}
    (hH : 2 ≤ H) (hX : X ≤ Q) (hmiss : ∀ z : ℕ, s < z → z ≤ s + X →
      Q < H * (a * (z : ZMod Q) ^ 2 - b).valMinAbs.natAbs) : X ^ 2 ≤ 2304 * H ^ 3 * Q := by
  let T := (Icc (-(2 * (H : ℤ))) (2 * (H : ℤ))).erase 0
  have hc : T.card = 4 * H := by
    unfold T
    rw [card_erase_of_mem (by simp), Int.card_Icc]
    omega
  let R := (X + 1) / 2
  have hr : R ≤ Q := by unfold R; omega
  let f (h : ℤ) (x : ZMod Q) :=
    ‖∑ j ∈ range R, stdAddChar ((h : ZMod Q) * a * (x + (j : ZMod Q)) ^ 2)‖
  let W := (range R).image (fun i : ℕ => ((s + 1 + i : ℕ) : ZMod Q))
  have hw : W.card = R := by
    refine (card_image_iff.mpr ?_).trans (card_range _)
    intro i hi j hj he
    simp only [Nat.cast_add, add_right_inj, ZMod.natCast_eq_natCast_iff] at he
    exact he.eq_of_lt_of_lt ((mem_range.mp hi).trans_le hr) ((mem_range.mp hj).trans_le hr)
  have hl (x : ZMod Q) (hx : x ∈ W) : (R : ℝ) ^ 2 ≤ 9 * T.card * ∑ h ∈ T, f h x ^ 2 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hh := large_bias_of_miss (H := H) (S := range R)
      (t := fun j => a * (((s + 1 + i : ℕ) : ZMod Q) + (j : ZMod Q)) ^ 2 - b) (by omega) (by
        intro j hj
        rw [mem_range] at hi hj
        unfold R at hi hj
        rw [← Nat.cast_add]
        exact hmiss _ (by omega) (by omega))
    rw [bias_sub_const _ (fun j => a * (((s + 1 + i : ℕ) : ZMod Q) + (j : ZMod Q)) ^ 2) b,
      card_range] at hh
    have hm : (R : ℝ) ≤ 3 * ∑ h ∈ T, f h ((s + 1 + i : ℕ) : ZMod Q) := by
      simpa only [bias, f, T, zsmul_eq_mul, mul_assoc] using hh
    have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ))
      (fun h => f h ((s + 1 + i : ℕ) : ZMod Q))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2, hcs]
  have hu (h : ℤ) (hh : h ∈ T) : ∑ x ∈ W, f h x ^ 2 ≤ (R : ℝ) * (4 * H * Q) := by
    have hv : h.natAbs ≤ 2 * H := by
      have := mem_Icc.mp (mem_of_mem_erase hh)
      omega
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun _ _ _ => sq_nonneg _)).trans ?_
    refine (quadratic_shift_moment hr ha (ne_of_mem_erase hh)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 2 * h.natAbs ≤ 4 * H by omega)
  have hl' := sum_le_sum hl
  rw [← Finset.mul_sum, sum_comm, sum_const, nsmul_eq_mul, hw] at hl'
  have hu' := sum_le_sum hu
  rw [sum_const, nsmul_eq_mul] at hu'
  have hm := hl'.trans (mul_le_mul_of_nonneg_left hu' (by positivity))
  rw [hc, Nat.cast_mul, Nat.cast_ofNat] at hm
  have he : R ^ 2 ≤ 576 * H ^ 3 * Q := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · simp [hR]
    have : (R : ℝ) ^ 2 ≤ 576 * (H : ℝ) ^ 3 * Q := by
      apply le_of_mul_le_mul_left _ (show 0 < (R : ℝ) by exact_mod_cast hR)
      linarith only [hm]
    exact_mod_cast this
  have hx : X ≤ 2 * R := by unfold R; omega
  linarith only [Nat.pow_le_pow_left hx 2, he]

private def shortSteps (X : ℕ) (u : ZMod Q) :=
  (Icc 1 X).filter fun (j : ℕ) => X * (u * (j : ZMod Q)).valMinAbs.natAbs ≤ Q

private lemma step_bucket {X : ℕ} (u : ZMod Q) {S : Finset ℕ} (hs : S ⊆ range X)
    (hb : ∀ i ∈ S, ∀ j ∈ S,
      X * (u * (i : ZMod Q)).valMinAbs.natAbs / Q = X * (u * (j : ZMod Q)).valMinAbs.natAbs / Q)
    (hsign : ∀ i ∈ S, ∀ j ∈ S,
      (0 ≤ (u * (i : ZMod Q)).valMinAbs ↔ 0 ≤ (u * (j : ZMod Q)).valMinAbs)) :
    S.card ≤ (shortSteps X u).card + 1 := by
  rcases S.eq_empty_or_nonempty with he | hn
  · simp [he]
  let j := S.min' hn
  have hj : j ∈ S := S.min'_mem _
  have hm (i : ℕ) (hi : i ∈ S) : j ≤ i := S.min'_le _ hi
  have hmap : Set.MapsTo (fun i => i - j) (↑S) (↑(insert 0 (shortSteps X u))) := by
    intro i hi
    change i - j ∈ insert 0 (shortSteps X u)
    rcases (hm i hi).eq_or_lt with he | hl
    · simp [he]
    have h1 := Nat.lt_div_mul_add (a := X * (u * (i : ZMod Q)).valMinAbs.natAbs) (NeZero.pos Q)
    have h2 := Nat.lt_div_mul_add (a := X * (u * (j : ZMod Q)).valMinAbs.natAbs) (NeZero.pos Q)
    rw [hb i hi j hj] at h1
    rw [hb j hj i hi] at h2
    have h3 := Nat.div_mul_le_self (X * (u * (j : ZMod Q)).valMinAbs.natAbs) Q
    have h4 := Nat.div_mul_le_self (X * (u * (i : ZMod Q)).valMinAbs.natAbs) Q
    have hi' := mem_range.mp (hs hi)
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
    rw [Nat.cast_sub hl.le, mul_sub]
    refine le_trans (Nat.mul_le_mul_left _ (ZMod.natAbs_min_of_le_div_two Q
      (u * (i : ZMod Q) - u * (j : ZMod Q)).valMinAbs
      ((u * (i : ZMod Q)).valMinAbs - (u * (j : ZMod Q)).valMinAbs) (by simp)
      (natAbs_valMinAbs_le _))) ?_
    have he := hsign i hi j hj
    rcases le_total (u * (i : ZMod Q)).valMinAbs.natAbs (u * (j : ZMod Q)).valMinAbs.natAbs
      with h | h
    · rw [show ((u * (i : ZMod Q)).valMinAbs - (u * (j : ZMod Q)).valMinAbs).natAbs =
        (u * (j : ZMod Q)).valMinAbs.natAbs - (u * (i : ZMod Q)).valMinAbs.natAbs by omega,
        Nat.mul_sub]
      omega
    · rw [show ((u * (i : ZMod Q)).valMinAbs - (u * (j : ZMod Q)).valMinAbs).natAbs =
        (u * (i : ZMod Q)).valMinAbs.natAbs - (u * (j : ZMod Q)).valMinAbs.natAbs by omega,
        Nat.mul_sub]
      omega
  exact (card_le_card_of_injOn _ hmap (fun i hi l hl h => by
    have := hm i hi; have := hm l hl; omega)).trans (card_insert_le _ _)

private lemma kernel_weight {X m : ℕ} (hm : m ≤ X) (t : ZMod Q) :
    ‖kernelSum t m‖ ≤ X * ((↑(X * t.valMinAbs.natAbs / Q + 1 : ℕ) : ℝ)⁻¹) := by
  have htriv : ‖kernelSum t m‖ ≤ (X : ℝ) := by
    unfold kernelSum
    refine (norm_sum_le _ _).trans ?_
    simpa using hm
  have hprod : ‖kernelSum t m‖ * ‖stdAddChar t - 1‖ ≤ 2 := by
    rw [← norm_mul, kernelSum, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_char, one_pow, norm_one]; norm_num
  let k := X * t.valMinAbs.natAbs / Q
  change _ ≤ (X : ℝ) * ((↑(k + 1) : ℝ)⁻¹)
  have hq : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hk : (k : ℝ) * Q ≤ X * (t.valMinAbs.natAbs : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have h0 : (k : ℝ) * Q * 4 ≤ X * ((Q : ℝ) * ‖stdAddChar t - 1‖) := by
    linarith only [hk, mul_le_mul_of_nonneg_left (char_bound t) (Nat.cast_nonneg X : (0 : ℝ) ≤ X)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
  rcases Nat.eq_zero_or_pos k with hk' | hk'
  · simpa [hk']
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk'
  apply le_of_mul_le_mul_left _ hq
  linarith only [mul_le_mul_of_nonneg_right h0 (norm_nonneg (kernelSum t m)),
    mul_le_mul_of_nonneg_left hprod (show 0 ≤ (X : ℝ) * Q by positivity),
    mul_le_mul_of_nonneg_right hk1 (show 0 ≤ (Q : ℝ) * ‖kernelSum t m‖ by positivity)]

private lemma kernel_weight_sum (X : ℕ) (u : ZMod Q) :
    ∑ j ∈ range X, ‖kernelSum (u * (j : ZMod Q)) (X - j)‖ ≤
      (2 : ℝ) * ((shortSteps X u).card + 1) * X * (1 + Real.log X) := by
  let f (j : ℕ) := X * (u * (j : ZMod Q)).valMinAbs.natAbs / Q + 1
  have hmap (j : ℕ) (hj : j ∈ range X) : f j ∈ Icc 1 X := by
    have hlt : X * (u * (j : ZMod Q)).valMinAbs.natAbs < X * Q :=
      Nat.mul_lt_mul_of_pos_left (by
        have := natAbs_valMinAbs_le (u * (j : ZMod Q))
        have := NeZero.pos Q; omega)
        (by have := mem_range.mp hj; omega)
    have := (Nat.div_lt_iff_lt_mul (NeZero.pos Q)).mpr hlt
    exact mem_Icc.mpr ⟨Nat.succ_pos _, this⟩
  have hfiber (k : ℕ) : ((range X).filter fun j => f j = k).card ≤
      2 * ((shortSteps X u).card + 1) := by
    let S := (range X).filter fun j => f j = k
    let p (j : ℕ) := 0 ≤ (u * (j : ZMod Q)).valMinAbs
    have hp (T : Finset ℕ) (ht : T ⊆ S) (he : ∀ i ∈ T, ∀ j ∈ T, p i ↔ p j) :
        T.card ≤ (shortSteps X u).card + 1 := by
      refine step_bucket u (ht.trans (filter_subset _ _)) ?_ he
      intro i hi j hj
      exact Nat.add_right_cancel ((mem_filter.mp (ht hi)).2.trans (mem_filter.mp (ht hj)).2.symm)
    have h1 := hp _ (filter_subset p S) (fun i hi j hj => iff_of_true (mem_filter.mp hi).2
      (mem_filter.mp hj).2)
    have h2 := hp _ (filter_subset (fun i => ¬ p i) S) (fun i hi j hj => iff_of_false
      (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    change S.card ≤ _
    have := card_filter_add_card_filter_not (s := S) p
    omega
  refine (sum_le_sum fun j hj => kernel_weight (Nat.sub_le X j) (u * (j : ZMod Q))).trans ?_
  rw [← sum_fiberwise_of_maps_to' hmap (fun i => (X : ℝ) * (i : ℝ)⁻¹)]
  have hsum : ∑ k ∈ Icc 1 X, (k : ℝ)⁻¹ ≤ 1 + Real.log X := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log X
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber k) (by positivity)

private lemma triangle_sum {M : Type*} [AddCommMonoid M] (X : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ range X, ∑ j ∈ range X, f i j =
      (∑ d ∈ range X, ∑ j ∈ range (X - d), f (j + d) j) +
        ∑ d ∈ (range X).erase 0, ∑ j ∈ range (X - d), f j (j + d) := by
  have tri (g : ℕ → ℕ → M) (S : Finset ℕ) :
      (∑ j ∈ range X, ∑ i ∈ range X with j ≤ i ∧ i - j ∈ S, g i j) =
        ∑ d ∈ S, ∑ j ∈ range (X - d), g (j + d) j := by
    have h (j : ℕ) (hj : j ∈ range X) :
        ∑ i ∈ range X with j ≤ i ∧ i - j ∈ S, g i j =
            ∑ d ∈ S, if j < X - d then g (j + d) j else 0 := by
      rw [← sum_filter]
      apply sum_bij' (fun i _ => i - j) (fun d _ => j + d)
      · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; exact ⟨hi.2.2, by omega⟩
      · intro d hd; simp only [mem_filter, mem_range] at hd ⊢
        exact ⟨by omega, by omega, by simpa using hd.1⟩
      · intro i hi; simp only [mem_filter, mem_range] at hi; omega
      · intro d hd; omega
      · intro i hi; simp only [mem_filter, mem_range] at hi; congr 1; omega
    rw [sum_congr rfl h, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, show ((range X).filter fun j => j < X - d) = range (X - d) by
      ext; simp; omega]
  rw [← tri f, ← tri (fun i j => f j i)]
  simp only [sum_filter]
  conv_rhs => rhs; rw [sum_comm]
  rw [sum_comm (s := range X) (t := range X) (f := f), ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range, mem_erase] at hj hi ⊢
  split_ifs <;> first | omega | simp

private lemma quadratic_diff_sum (s X d : ℕ) (c : ZMod Q) :
    ‖∑ j ∈ range (X - d), stdAddChar (c * (↑(s + (j + d) : ℕ) : ZMod Q) ^ 2) *
      conj (stdAddChar (c * (↑(s + j : ℕ) : ZMod Q) ^ 2))‖ =
      ‖kernelSum (2 * c * (d : ZMod Q)) (X - d)‖ := by
  let b := c * (2 * s * d + (d : ZMod Q) ^ 2)
  have he (j : ℕ) : stdAddChar (c * (↑(s + (j + d) : ℕ) : ZMod Q) ^ 2) *
      conj (stdAddChar (c * (↑(s + j : ℕ) : ZMod Q) ^ 2)) =
      stdAddChar b * stdAddChar (2 * c * (d : ZMod Q)) ^ j := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 1; unfold b; push_cast; ring
  simp_rw [he]
  rw [← Finset.mul_sum, norm_mul, norm_char, one_mul]; rfl

private lemma quadratic_weyl (s X : ℕ) (c : ZMod Q) :
    ‖∑ z ∈ Ioc s (s + X), stdAddChar (c * (z : ZMod Q) ^ 2)‖ ^ 2 ≤
      4 * ((shortSteps X (2 * c)).card + 1 : ℝ) * X * (1 + Real.log X) := by
  let f (i : ℕ) := stdAddChar (c * (↑(s + 1 + i : ℕ) : ZMod Q) ^ 2)
  let g (d : ℕ) := ∑ j ∈ range (X - d), f (j + d) * conj (f j)
  have he (d : ℕ) : ‖g d‖ = ‖kernelSum (2 * c * (d : ZMod Q)) (X - d)‖ :=
    quadratic_diff_sum (s + 1) X d c
  rw [show Ioc s (s + X) = Ico (s + 1) (s + X + 1) by ext; simp, sum_Ico_eq_sum_range,
    show s + X + 1 - (s + 1) = X by omega]
  have hid : (↑(‖∑ i ∈ range X, f i‖ ^ 2 : ℝ) : ℂ) =
      (∑ d ∈ range X, g d) + conj (∑ d ∈ (range X).erase 0, g d) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [triangle_sum X (fun i j => f i * conj (f j))]
    simp only [g, map_sum, map_mul, starRingEnd_self_apply]
    congr 1
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have h := kernel_weight_sum X (2 * c)
  have hbound (S : Finset ℕ) (hs : S ⊆ range X) : ‖∑ d ∈ S, g d‖ ≤
      (2 : ℝ) * ((shortSteps X (2 * c)).card + 1) * X * (1 + Real.log X) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [he]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans h
  have hb := (norm_add_le (∑ d ∈ range X, g d) (conj (∑ d ∈ (range X).erase 0, g d)))
  rw [← hid, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_conj] at hb
  change ‖∑ i ∈ range X, f i‖ ^ 2 ≤ _
  linarith only [hb, hbound _ (Subset.refl _), hbound _ (erase_subset 0 (range X))]

private lemma quadratic_bias_upper (s X H : ℕ) (a : ZMod Q) :
    bias (Ioc s (s + X)) (fun z => a * (z : ZMod Q) ^ 2) H ^ 2 ≤
      32 * H * ((∑ h ∈ Icc 1 (2 * H), (shortSteps X (2 * a * (h : ZMod Q))).card : ℕ) +
        2 * (H : ℝ)) * X * (1 + Real.log X) := by
  let f (h : ℤ) := ‖∑ z ∈ Ioc s (s + X), stdAddChar (h • (a * (z : ZMod Q) ^ 2))‖
  let S := Icc 1 (2 * H)
  let T := (Icc (-(2 * (H : ℤ))) (2 * (H : ℤ))).erase 0
  let g (i : ℕ) := (i : ℤ)
  let k (i : ℕ) := -(i : ℤ)
  have ht : T = S.image g ∪ S.image k := by
    ext h; simp only [T, S, g, k, mem_erase, mem_union, mem_image, mem_Icc]
    constructor
    · intro h'
      rcases le_total 0 h with h0 | h0
      · exact Or.inl ⟨h.natAbs, by omega, by omega⟩
      · exact Or.inr ⟨h.natAbs, by omega, by omega⟩
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩) <;> omega
  have hd : Disjoint (S.image g) (S.image k) := by
    simp only [Finset.disjoint_left, S, g, k, mem_image, mem_Icc]
    rintro h ⟨i, hi, he⟩ ⟨j, hj, hf⟩; omega
  have hk (i : ℕ) : f (k i) = f (g i) := by
    simp only [k, g, f, neg_smul, AddChar.map_neg_eq_conj, ← map_sum, Complex.norm_conj]
  change (∑ h ∈ T, f h) ^ 2 ≤ _
  rw [ht, sum_union hd, sum_image (by intro i hi j hj he; simpa [g] using he),
    sum_image (by intro i hi j hj he; simpa [k] using he)]
  simp_rw [hk]
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => f (g i))
  have hc : S.card = 2 * H := by simp [S]
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, hc, mul_one, Nat.cast_mul,
    Nat.cast_ofNat] at hcs
  have h1 (h : ℕ) (_ : h ∈ S) : f (g h) ^ 2 ≤
      4 * ((shortSteps X (2 * a * (h : ZMod Q))).card + 1 : ℝ) * X * (1 + Real.log X) := by
    have he := quadratic_weyl s X ((h : ZMod Q) * a)
    rw [show 2 * ((h : ZMod Q) * a) = 2 * a * h by ring] at he
    simpa only [f, g, zsmul_eq_mul, Int.cast_natCast, mul_assoc] using he
  have h2 := sum_le_sum h1
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_add_distrib,
    sum_const, nsmul_eq_mul, hc, Nat.cast_mul, Nat.cast_ofNat, mul_one] at h2
  rw [Nat.cast_sum]
  change _ ≤ 32 * H * ((∑ h ∈ S, ((shortSteps X (2 * a * (h : ZMod Q))).card : ℝ)) +
        2 * (H : ℝ)) * X * (1 + Real.log X)
  linarith only [hcs, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg H : (0 : ℝ) ≤ H)]

private def boxHits (X B : ℕ) (u : ZMod Q) :=
  (Icc 1 (B * X)).filter fun (j : ℕ) => X * (u * (j : ZMod Q)).valMinAbs.natAbs ≤ Q

private lemma short_of_many_hits {X B : ℕ} (hX : 0 < X) (hB : 0 < B) (u : ZMod Q)
    (hcard : 18 * B < (boxHits X B u).card) :
    ∃ r : ℕ, 0 < r ∧ r ≤ X ∧ B * X * (u * (r : ZMod Q)).valMinAbs.natAbs ≤ Q ∧
      ∀ i ∈ boxHits X B u, (r : ℤ) * (u * (i : ZMod Q)).valMinAbs =
        (i : ℤ) * (u * (r : ZMod Q)).valMinAbs := by
  let S := boxHits X B u
  let z (i : ℕ) := (u * (i : ZMod Q)).valMinAbs
  let size (i : ℕ) := max (i * Q) (B * X * X * (z i).natAbs)
  have hq := NeZero.pos Q
  have hs (i : ℕ) (hi : i ∈ S) : 0 < i ∧ i ≤ B * X ∧ X * (z i).natAbs ≤ Q := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
    rw [mem_Icc] at h₁
    exact ⟨h₁.1, h₁.2, h₂⟩
  obtain ⟨r, hr, hmin⟩ := exists_min_image S size (card_pos.mp ((Nat.zero_le _).trans_lt hcard))
  obtain ⟨hr0, hr1, hr2⟩ := hs _ hr
  let D := size r
  have hD : D ≤ B * X * Q := max_le (Nat.mul_le_mul_right _ hr1)
    (by rw [mul_assoc (B * X) X]; exact Nat.mul_le_mul_left _ hr2)
  have hrq : r * Q ≤ D := le_max_left _ _
  have hrz : B * X * X * (z r).natAbs ≤ D := le_max_right _ _
  have hd : 0 < D := (Nat.mul_pos hr0 hq).trans_le hrq
  let det (i : ℕ) := (r : ℤ) * z i - (i : ℤ) * z r
  have div (i : ℕ) : (Q : ℤ) ∣ det i := by
    rw [← intCast_zmod_eq_zero_iff_dvd]
    simp only [det, z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, coe_valMinAbs]; ring
  let J (i : ℕ) := det i / Q
  have hJ (i : ℕ) : det i = (Q : ℤ) * J i := (Int.mul_ediv_cancel' (div i)).symm
  let R := 2 * D / (X * Q)
  let T := Icc (-(R : ℤ)) (R : ℤ)
  have hmap (i : ℕ) (hi : i ∈ S) : J i ∈ T := by
    obtain ⟨_, hi1, hi2⟩ := hs _ hi
    have hdet : X * (det i).natAbs ≤ 2 * D := by
      apply (Nat.mul_le_mul_left X (Int.natAbs_sub_le ((r : ℤ) * z i) ((i : ℤ) * z r))).trans
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      linarith only [Nat.mul_le_mul_left r hi2, hrq, hrz,
        Nat.mul_le_mul_right (X * (z r).natAbs) hi1]
    rw [hJ, Int.natAbs_mul, Int.natAbs_natCast, ← mul_assoc, mul_comm (X * Q)] at hdet
    have he : (J i).natAbs ≤ R := (Nat.le_div_iff_mul_le (by positivity)).mpr hdet
    rw [mem_Icc]; omega
  by_cases hsmall : 2 * D < X * Q
  · have hle : D ≤ X * Q := by omega
    refine ⟨r, hr0, (Nat.mul_le_mul_right_iff hq).mp (hrq.trans hle), ?_, ?_⟩
    · apply (Nat.mul_le_mul_left_iff hX).mp
      rw [show X * (B * X * (u * (r : ZMod Q)).valMinAbs.natAbs) = B * X * X * (z r).natAbs by
        unfold z; ring]
      exact hrz.trans hle
    intro i hi
    have hj := hmap i hi
    have hR0 : R = 0 := Nat.div_eq_of_lt hsmall
    simp only [T, mem_Icc, hR0, Nat.cast_zero, neg_zero] at hj
    have hh := hJ i
    rw [show J i = 0 by omega, mul_zero] at hh
    exact sub_eq_zero.mp hh
  let M := 2 * B * X * Q / D
  have hdiff (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hle : j ≤ i) (he : J i = J j) :
      (i - j) / r ≤ M ∧ (i ≠ j → r ≤ i - j) := by
    obtain ⟨_, hi1, hi2⟩ := hs _ hi
    obtain ⟨_, hj1, hj2⟩ := hs _ hj
    have heq : (r : ℤ) * (z i - z j) = ((i - j : ℕ) : ℤ) * z r := by
      rw [Nat.cast_sub hle]
      have hh : det i = det j := by rw [hJ, hJ, he]
      unfold det at hh; linarith only [hh]
    have heq' := congrArg Int.natAbs heq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at heq'
    constructor
    · apply (Nat.le_div_iff_mul_le hd).mpr
      apply (Nat.mul_le_mul_left_iff hr0).mp
      rw [← Nat.mul_assoc]
      apply (Nat.mul_le_mul_right D (Nat.mul_div_le (i - j) r)).trans
      change (i - j) * max _ _ ≤ _
      rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
      refine max_le ?_ ?_
      · have h := (Nat.sub_le i j).trans hi1
        linarith only [Nat.mul_le_mul_right (r * Q) h, Nat.zero_le (B * X * r * Q)]
      · have h := (Nat.mul_le_mul_left X (Int.natAbs_sub_le (z i) (z j)))
        rw [Nat.mul_add] at h
        have h' : X * (z i - z j).natAbs ≤ 2 * Q := by omega
        linarith only [Nat.mul_le_mul_left (B * X * r) h',
          congrArg (fun n => B * X * X * n) heq']
    intro hne
    by_contra! hlt
    have hz : (z (i - j)).natAbs ≤ (z i - z j).natAbs := by
      apply natAbs_min_of_le_div_two Q
      · simp only [z, coe_valMinAbs, Int.cast_sub, Nat.cast_sub hle, mul_sub]
      · exact natAbs_valMinAbs_le _
    have hz' : (z i - z j).natAbs ≤ (z r).natAbs := by
      apply (Nat.mul_le_mul_left_iff hr0).mp
      exact heq'.trans_le (Nat.mul_le_mul_right _ hlt.le)
    have hm : i - j ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      (Nat.mul_le_mul_left X (hz.trans hz')).trans hr2⟩
    apply (not_lt_of_ge (hmin (i - j) hm))
    refine max_lt (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hq) hrq) ?_
    rcases Nat.eq_zero_or_pos (z r).natAbs with hzr | hzr
    · have : (z (i - j)).natAbs = 0 := by omega
      rw [this, mul_zero]; exact hd
    have hz'' : (z i - z j).natAbs < (z r).natAbs :=
      (Nat.mul_lt_mul_left hr0).mp (heq'.trans_lt (Nat.mul_lt_mul_of_pos_right hlt hzr))
    exact (Nat.mul_lt_mul_of_pos_left (hz.trans_lt hz'') (by positivity)).trans_le hrz
  have hf (t : ℤ) (_ : t ∈ T) : (S.filter fun i => J i = t).card ≤ M + 1 := by
    let F := S.filter fun i => J i = t
    rcases F.eq_empty_or_nonempty with he | hn
    · change F.card ≤ _; simp [he]
    let m := F.min' hn
    have hm : m ∈ F := F.min'_mem _
    have hle (i : ℕ) (hi : i ∈ F) : m ≤ i := F.min'_le _ hi
    have hdif (i j : ℕ) (hi : i ∈ F) (hj : j ∈ F) (hl : j ≤ i) :=
      hdiff i j (mem_filter.mp hi).1 (mem_filter.mp hj).1 hl
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have hmaps : Set.MapsTo (fun i => (i - m) / r) (↑F) (↑(range (M + 1))) := by
      exact fun i hi => mem_range.mpr (Nat.lt_succ_iff.mpr (hdif i m hi hm (hle i hi)).1)
    have hstrict (i j : ℕ) (hi : i ∈ F) (hj : j ∈ F) (hlt : j < i) : (j - m) / r < (i - m) / r := by
      have hex := (hdif i j hi hj hlt.le).2 hlt.ne'
      apply Nat.succ_le_iff.mp
      apply (Nat.le_div_iff_mul_le hr0).mpr
      rw [Nat.succ_mul]
      have := hle j hj
      have := Nat.div_mul_le_self (j - m) r
      omega
    refine (card_le_card_of_injOn _ hmaps ?_).trans_eq (card_range _)
    intro i hi j hj he
    change (i - m) / r = (j - m) / r at he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((hstrict j i hj hi h).ne he)
    · exact h
    · exact False.elim ((hstrict i j hi hj h).ne he.symm)
  have hc := card_le_mul_card_image_of_maps_to hmap (M + 1) hf
  have ht : T.card = 2 * R + 1 := by unfold T; rw [Int.card_Icc]; omega
  rw [ht] at hc
  have hM : (M + 1) * D ≤ 3 * B * X * Q := by
    rw [Nat.succ_mul]; unfold M; linarith only [Nat.div_mul_le_self (2 * B * X * Q) D, hD]
  have hR : (2 * R + 1) * (X * Q) ≤ 6 * D := by
    rw [Nat.succ_mul, Nat.mul_assoc]; unfold R; have := Nat.div_mul_le_self (2 * D) (X * Q); omega
  have hbound : S.card ≤ 18 * B := by
    apply (Nat.mul_le_mul_right_iff (show 0 < D * (X * Q) by positivity)).mp
    calc _ ≤ (M + 1) * (2 * R + 1) * (D * (X * Q)) := Nat.mul_le_mul_right _ hc
      _ = ((M + 1) * D) * ((2 * R + 1) * (X * Q)) := by ring
      _ ≤ (3 * B * X * Q) * (6 * D) := Nat.mul_le_mul hM hR
      _ = _ := by ring
  exact False.elim (hcard.not_ge hbound)

private def tau (n : ℕ) := n.divisors.card

private lemma tau_mul (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  have h : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun t => t.1 * t.2) := by
    intro n hn
    obtain ⟨hd, hp⟩ := Nat.mem_divisors.mp hn
    obtain ⟨i, j, hi, hj, he⟩ := Nat.dvd_mul.mp hd
    exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hi, left_ne_zero_of_mul hp⟩,
      Nat.mem_divisors.mpr ⟨hj, right_ne_zero_of_mul hp⟩⟩, he⟩
  exact (card_le_card h).trans (card_image_le.trans_eq (card_product _ _))

private lemma tau_small_divisor {A n : ℕ} (ha : 1 ≤ A) (hn : 0 < n) {k : ℕ} (hb : n ≤ A ^ k) :
    ∃ d ∈ Icc 1 A, d ∣ n ∧ tau n ≤ (2 * tau d) ^ k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hb
    refine ⟨1, mem_Icc.mpr ⟨le_rfl, ha⟩, one_dvd _, ?_⟩
    exact (Nat.card_divisors_le_self n).trans (by simpa using hb)
  | succ k ih =>
    by_cases h : n ≤ A
    · refine ⟨n, mem_Icc.mpr ⟨hn, h⟩, dvd_refl _, ?_⟩
      exact (show tau n ≤ 2 * tau n by omega).trans (Nat.le_self_pow (by omega) _)
    let S := n.divisors.filter (A < ·)
    have hs : S.Nonempty := ⟨n, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩,
      lt_of_not_ge h⟩⟩
    let m := S.min' hs
    obtain ⟨hm, ham⟩ := mem_filter.mp (show m ∈ S from S.min'_mem _)
    obtain ⟨t, ht⟩ := (Nat.mem_divisors.mp hm).1
    have hm1 : m ≠ 1 := by omega
    have hp := Nat.minFac_prime hm1
    obtain ⟨v, hv⟩ := Nat.minFac_dvd m
    have hv0 : 0 < v := Nat.pos_of_ne_zero (fun he => by rw [he, mul_zero] at hv; omega)
    have hv' : v < m := by
      calc v = 1 * v := (one_mul _).symm
        _ < m.minFac * v := Nat.mul_lt_mul_of_pos_right hp.one_lt hv0
        _ = m := hv.symm
    have hd : v ∣ n := dvd_trans (dvd_of_mul_left_eq _ hv.symm) (Nat.mem_divisors.mp hm).1
    have hvA : v ≤ A := by
      by_contra! hlt
      exact hv'.not_ge (S.min'_le v (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, hlt⟩))
    have ht0 : 0 < t := Nat.pos_of_ne_zero (fun he => by rw [he, mul_zero] at ht; omega)
    have htA : t ≤ A ^ k := by
      apply (Nat.mul_le_mul_left_iff (show 0 < A by omega)).mp
      rw [pow_succ'] at hb
      exact (Nat.mul_le_mul_right _ ham.le).trans (ht ▸ hb)
    obtain ⟨w, hw, hw', htw⟩ := ih ht0 htA
    have haux : tau n ≤ 2 * tau v * (2 * tau w) ^ k := by
      rw [ht]
      refine (tau_mul m t).trans (Nat.mul_le_mul ?_ htw)
      have he : tau m.minFac = 2 := by simp [tau, hp.divisors, Ne.symm hp.ne_one]
      have := tau_mul m.minFac v
      rwa [← hv, he] at this
    rcases le_total (tau v) (tau w) with h | h
    · refine ⟨w, hw, hw'.trans (dvd_of_mul_left_eq _ ht.symm), haux.trans ?_⟩
      rw [pow_succ']; gcongr
    · refine ⟨v, mem_Icc.mpr ⟨hv0, hvA⟩, hd, haux.trans ?_⟩
      rw [pow_succ']; gcongr

private noncomputable def tauWeight (k n : ℕ) : ℝ := (tau n : ℝ) ^ k * (n : ℝ)⁻¹

private lemma tau_weight_bound {A : ℕ} (k : ℕ) :
    ∑ n ∈ Icc 1 A, tauWeight k n ≤ (1 + Real.log A) ^ (2 ^ k : ℕ) := by
  let S := Icc 1 A
  induction k with
  | zero =>
    simpa only [tauWeight, pow_zero, one_mul, pow_one, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log A
  | succ k ih =>
    rw [pow_succ, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold tauWeight; positivity) ih 2)
    rw [sq, sum_mul_sum]
    have hmul (i j : ℕ) : tauWeight k (i * j) ≤ tauWeight k i * tauWeight k j := by
      unfold tauWeight
      rw [Nat.cast_mul, mul_inv, mul_mul_mul_comm ((tau i : ℝ) ^ k), ← mul_pow]
      gcongr
      exact_mod_cast tau_mul i j
    have hmap (n : ℕ) (hn : n ∈ S) (d : ℕ) (hd : d ∈ n.divisors) :
        (d, n / d) ∈ S ×ˢ S := by
      obtain ⟨hn0, hn'⟩ := mem_Icc.mp hn
      obtain ⟨hd', _⟩ := Nat.mem_divisors.mp hd
      have hd0 := Nat.pos_of_dvd_of_pos hd' hn0
      have hd1 := Nat.le_of_dvd hn0 hd'
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd0, hd1.trans hn'⟩,
        mem_Icc.mpr ⟨Nat.div_pos hd1 hd0, (Nat.div_le_self _ _).trans hn'⟩⟩
    let T := S.sigma Nat.divisors
    let f (p : (i : ℕ) × ℕ) := (p.2, p.1 / p.2)
    have he (p : (i : ℕ) × ℕ) (hp : p ∈ T) : (f p).1 * (f p).2 = p.1 :=
      Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    have hi : Set.InjOn f (↑T) := by
      rintro ⟨i, d⟩ h ⟨j, e⟩ h' hh
      have hde : d = e := congrArg Prod.fst hh
      have hij := (he _ h).symm.trans ((congrArg (fun t => t.1 * t.2) hh).trans (he _ h'))
      simp only at hij
      rw [hde, hij]
    have hs : T.image f ⊆ S ×ˢ S := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact hmap _ (mem_sigma.mp hp).1 _ (mem_sigma.mp hp).2
    rw [← sum_product']
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (by intros; unfold tauWeight; positivity))
    rw [sum_image hi]
    refine le_trans ?_ (sum_le_sum (fun p (_ : p ∈ T) => hmul (f p).1 (f p).2))
    have heq := sum_congr (s₁ := T) rfl (fun p hp => congrArg (tauWeight k) (he p hp))
    rw [heq, sum_sigma]
    refine sum_le_sum fun n hn => ?_
    change tauWeight (k + 1) n ≤ ∑ _i ∈ n.divisors, tauWeight k n
    rw [sum_const, nsmul_eq_mul, tauWeight, tauWeight, pow_succ']
    simp [tau, mul_assoc]

private def nearDen (X M A : ℕ) (u : ZMod Q) (r : ℕ) : Prop :=
  0 < r ∧ r ≤ A * X ∧ M * X * (u * (r : ZMod Q)).valMinAbs.natAbs ≤ A * Q

private def onLine (u : ZMod Q) (r i : ℕ) : Prop :=
  (r : ℤ) * (u * (i : ZMod Q)).valMinAbs = (i : ℤ) * (u * (r : ZMod Q)).valMinAbs

private lemma short_divisible {X M A : ℕ} {u : ZMod Q} (hX : 0 < X)
    {S : Finset ℕ} (hs : S ⊆ boxHits X M u)
    (hoff : ∀ i ∈ S, ∀ r, nearDen X M A u r → ¬onLine u r i)
    {d : ℕ} (hd : 1 ≤ d) (hdA : d ≤ A) (hdM : d ≤ M) :
    d * (S.filter fun i => d ∣ i).card ≤ 36 * M := by
  let B := M / d + 1
  have hb : 0 < B := Nat.succ_pos _
  have hmb : M ≤ d * B := by
    have := Nat.lt_div_mul_add (a := M) hd
    unfold B; rw [Nat.mul_succ, mul_comm d]; omega
  have hbm : d * B ≤ 2 * M := by
    have := Nat.mul_div_le M d
    unfold B; rw [Nat.mul_succ]; omega
  let v := u * (d : ZMod Q)
  let F := S.filter fun i => d ∣ i
  have hdiv (i : ℕ) (hi : i ∈ F) : d * (i / d) = i := Nat.mul_div_cancel' (mem_filter.mp hi).2
  have he (i : ℕ) (hi : i ∈ F) : v * (↑(i / d) : ZMod Q) = u * i := by
    unfold v; rw [mul_assoc, ← Nat.cast_mul, hdiv _ hi]
  have hmap : Set.MapsTo (fun i => i / d) (↑F) (↑(boxHits X B v)) := by
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_filter.mp (hs (mem_filter.mp hi).1)
    obtain ⟨h₃, h₄⟩ := mem_Icc.mp h₁
    have h5 := hdiv _ hi
    have h6 : i / d ≤ B * X := by
      apply (Nat.mul_le_mul_left_iff hd).mp
      rw [h5, ← mul_assoc]; exact h₄.trans (Nat.mul_le_mul_right _ hmb)
    have h7 : 0 < i / d := Nat.div_pos (Nat.le_of_dvd h₃ (mem_filter.mp hi).2) hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h7, h6⟩, ?_⟩
    change X * (v * (↑(i / d) : ZMod Q)).valMinAbs.natAbs ≤ Q
    rwa [he i hi]
  have hi : Set.InjOn (fun i => i / d) (↑F) := fun i hi j hj h =>
    (hdiv _ hi).symm.trans ((congrArg (d * ·) h).trans (hdiv _ hj))
  by_cases hf : F.card ≤ 18 * B
  · exact (Nat.mul_le_mul_left d hf).trans (by linarith only [hbm])
  obtain ⟨r, hr, hrx, hrv, hline⟩ := short_of_many_hits hX hb v
    ((lt_of_not_ge hf).trans_le (card_le_card_of_injOn _ hmap hi))
  obtain ⟨i, hi'⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (lt_of_not_ge hf))
  have hr' : nearDen X M A u (d * r) := by
    refine ⟨Nat.mul_pos hd hr, Nat.mul_le_mul hdA hrx, ?_⟩
    rw [Nat.cast_mul, ← mul_assoc]
    calc _ ≤ (d * B) * X * (v * (r : ZMod Q)).valMinAbs.natAbs :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmb)
      _ = d * (B * X * (v * (r : ZMod Q)).valMinAbs.natAbs) := by ring
      _ ≤ _ := Nat.mul_le_mul hdA hrv
  have hli := hline _ (hmap hi')
  change (r : ℤ) * (v * (↑(i / d) : ZMod Q)).valMinAbs = _ at hli
  rw [he i hi'] at hli
  apply False.elim
  apply hoff _ (mem_filter.mp hi').1 _ hr'
  unfold onLine
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc u, mul_assoc (d : ℤ), hli,
    ← mul_assoc, ← Nat.cast_mul, hdiv i hi']

private lemma short_tau {X M A k : ℕ} {u : ZMod Q} (hX : 0 < X)
    (ha : 1 ≤ A) (haM : A ≤ M) (hb : M * X ≤ A ^ k) {S : Finset ℕ} (hs : S ⊆ boxHits X M u)
    (hoff : ∀ i ∈ S, ∀ r, nearDen X M A u r → ¬onLine u r i) :
    ∑ i ∈ S, (tau i : ℝ) ≤ (2 : ℝ) ^ k * (36 * M) * (1 + Real.log A) ^ (2 ^ k : ℕ) := by
  have h1 (i : ℕ) (hi : i ∈ S) : (tau i : ℝ) ≤ ∑ d ∈ Icc 1 A,
      if d ∣ i then (2 : ℝ) ^ k * (tau d : ℝ) ^ k else 0 := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp (hs hi)).1
    obtain ⟨d, hd, hdi, htd⟩ := tau_small_divisor ha h₁ (h₂.trans hb)
    refine le_trans ?_ (single_le_sum (f := fun d => if d ∣ i then
      (2 : ℝ) ^ k * (tau d : ℝ) ^ k else 0) (by intros; split <;> positivity) hd)
    rw [ite_eq_left hdi, ← mul_pow]
    exact_mod_cast htd
  refine (sum_le_sum h1).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (tau_weight_bound (A := A) k) (by positivity)))
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
  have h : (d : ℝ) * ((S.filter fun i => d ∣ i).card : ℝ) ≤ 36 * M := by
    exact_mod_cast short_divisible hX hs hoff hd1 hd2 (hd2.trans haM)
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd1
  rw [← sum_filter, sum_const, nsmul_eq_mul, tauWeight]
  calc _ = (2 : ℝ) ^ k * ((d : ℝ) * ((S.filter fun i => d ∣ i).card : ℝ)) *
        ((tau d : ℝ) ^ k * (d : ℝ)⁻¹) := by field_simp
    _ ≤ _ := by gcongr

omit [NeZero Q] in
private lemma count_steps_le {X M : ℕ} (u : ZMod Q) (f : ℕ → ℕ) (S : Finset ℕ)
    (hs : boxHits X M u ⊆ S)
    (hf : ∀ n ∈ S, ((Icc 1 M).filter fun h => h ∣ n).card ≤ f n) :
    ∑ h ∈ Icc 1 M, (shortSteps X (u * (h : ZMod Q))).card ≤ ∑ n ∈ S, f n := by
  have h (h : ℕ) (hh : h ∈ Icc 1 M) : (shortSteps X (u * (h : ZMod Q))).card ≤
      ∑ n ∈ S, if h ∣ n then 1 else (0 : ℕ) := by
    obtain ⟨hh₁, hh₂⟩ := mem_Icc.mp hh
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    refine card_le_card_of_injOn (fun i => h * i) ?_
      (fun i _ j _ he => Nat.eq_of_mul_eq_mul_left hh₁ he)
    intro i hi
    obtain ⟨hi', hu⟩ := mem_filter.mp hi
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi'
    refine mem_filter.mpr ⟨hs (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hh₁ hi₁,
      Nat.mul_le_mul hh₂ hi₂⟩, ?_⟩), dvd_mul_right _ _⟩
    change X * (u * (↑(h * i) : ZMod Q)).valMinAbs.natAbs ≤ Q
    rwa [Nat.cast_mul, ← mul_assoc]
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  simpa [← sum_filter] using hf n hn

private lemma minor_bias_estimate {M X A k : ℕ} (u : ZMod Q) (hX : 0 < X) (hM : 0 < M)
    (ha : 1 ≤ A) (haM : A ≤ M) (hb : M ^ 5 ≤ A ^ k)
    (hno : ∀ r, ¬ nearDen X M A u r) :
    (∑ h ∈ Icc 1 M, ((shortSteps X (u * (h : ZMod Q))).card : ℝ)) ≤
      (2 : ℝ) ^ k * (36 * M) * (1 + Real.log A) ^ (2 ^ k : ℕ) ∨
    (M ^ 4 < X ∧ ∑ h ∈ Icc 1 M, ((shortSteps X (u * (h : ZMod Q))).card : ℝ) ≤
      36 * (M : ℝ) ^ 2) := by
  let S := boxHits X M u
  have hoff : ∀ i ∈ S, ∀ r, nearDen X M A u r → ¬onLine u r i :=
    fun _ _ r hr => False.elim (hno r hr)
  by_cases hx : X ≤ M ^ 4
  · left
    have ht : M * X ≤ A ^ k := (Nat.mul_le_mul_left _ hx).trans
      ((show M * M ^ 4 = M ^ 5 by ring).le.trans hb)
    refine le_trans ?_ (short_tau hX ha haM ht (Subset.refl S) hoff)
    have hf (n : ℕ) (hn : n ∈ S) : ((Icc 1 M).filter fun h => h ∣ n).card ≤ tau n := by
      have hn' : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
      exact card_le_card fun _ hh => Nat.mem_divisors.mpr ⟨(mem_filter.mp hh).2, hn'.ne'⟩
    exact_mod_cast count_steps_le (X := X) u tau S (Subset.refl _) hf
  · right
    refine ⟨lt_of_not_ge hx, ?_⟩
    have hf (n : ℕ) (_ : n ∈ S) : ((Icc 1 M).filter fun h => h ∣ n).card ≤ M := by
      simpa using card_le_card (filter_subset (fun h => h ∣ n) (Icc 1 M))
    have h := count_steps_le (X := X) (M := M) u (fun _ => M) S (Subset.refl _) hf
    rw [sum_const, smul_eq_mul] at h
    have hs : S.card ≤ 36 * M := by
      simpa using short_divisible hX (Subset.refl S) hoff (d := 1) le_rfl ha hM
    have h' := h.trans (Nat.mul_le_mul_right M hs)
    rw [mul_assoc, ← sq] at h'
    exact_mod_cast h'

private lemma weyl_length {X H : ℕ} (s : ℕ) (a : ZMod Q) (hx : 0 < X)
    (hb : (X : ℝ) ≤ 3 * bias (Ioc s (s + X)) (fun z => a * (z : ZMod Q) ^ 2) H) :
    (X : ℝ) ≤ 288 * H * ((∑ h ∈ Icc 1 (2 * H), ((shortSteps X (2 * a * (h : ZMod Q))).card : ℝ)) +
      2 * H) * (1 + Real.log X) := by
  have hu := quadratic_bias_upper s X H a
  rw [Nat.cast_sum] at hu
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < X by exact_mod_cast hx)
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2, hu]

private lemma minor_arc_size {X H k A : ℕ} (s : ℕ) (a : ZMod Q) (hx : 0 < X) (hH : 2 ≤ H)
    (ha : 1 ≤ A) (haM : A ≤ 2 * H) (hk : (2 * H) ^ 5 ≤ A ^ k)
    (hb : (X : ℝ) ≤ 3 * bias (Ioc s (s + X)) (fun z => a * (z : ZMod Q) ^ 2) H)
    (hno : ∀ r, ¬ nearDen X (2 * H) A (2 * a) r) :
    (X : ℝ) ≤ 288 * H * ((2 : ℝ) ^ k * (36 * (2 * (H : ℝ))) * (1 + Real.log A) ^ (2 ^ k : ℕ) +
      2 * H) * (1 + Real.log X) ∨ (H : ℝ) ≤ 50000 * (1 + Real.log X) := by
  have h := weyl_length s a hx hb
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hx)
  rcases minor_bias_estimate (2 * a) hx (by omega) ha haM hk hno with h' | ⟨h', hs⟩
  · left
    push_cast at h'
    exact h.trans (by gcongr)
  right
  have hh : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  push_cast at hs
  have hbnd : (X : ℝ) ≤ 288 * H * (36 * (2 * (H : ℝ)) ^ 2 + 2 * H) * (1 + Real.log X) :=
    h.trans (by gcongr)
  have h4 : (2 * (H : ℝ)) ^ 4 < X := by exact_mod_cast h'
  apply le_of_mul_le_mul_left _ (show 0 < (H : ℝ) ^ 3 by positivity)
  linarith only [h4, hbnd, mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (H : ℝ) ^ 2 * (1 + Real.log X) by positivity),
    show 0 ≤ (H : ℝ) ^ 3 * (1 + Real.log X) by positivity, show 0 ≤ (H : ℝ) ^ 4 by positivity]

private lemma min_root {M : ℕ} (hM : 0 < M) : ∃ A : ℕ, 1 ≤ A ∧ A ≤ M ∧
    A ^ 10 ≤ 1024 * M ∧ M ^ 5 ≤ A ^ 50 := by
  have hb : ∃ a : ℕ, M ≤ a ^ 10 := ⟨M, Nat.le_self_pow (by decide) _⟩
  let A := Nat.find hb
  have ha : M ≤ A ^ 10 := Nat.find_spec hb
  have ha0 : 0 < A := Nat.pos_of_ne_zero (fun he => by simp [he, hM.ne'] at ha)
  refine ⟨A, ha0, Nat.find_min' hb (Nat.le_self_pow (by decide) M), ?_, ?_⟩
  · have h := Nat.find_min hb (show A - 1 < A by omega)
    by_cases ha1 : A = 1
    · simp [ha1]; omega
    calc A ^ 10 ≤ (2 * (A - 1)) ^ 10 := Nat.pow_le_pow_left (by omega) _
      _ = 1024 * (A - 1) ^ 10 := by rw [mul_pow]; norm_num
      _ ≤ _ := by gcongr; omega
  · simpa only [← pow_mul] using Nat.pow_le_pow_left ha 5

private lemma minor_logs (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ X A : ℕ, 1 ≤ X → X ≤ N → 1 ≤ A → A ≤ N →
      288 * ((2 : ℝ) ^ k * 72 * (1 + Real.log A) ^ (2 ^ k : ℕ) + 2) * (1 + Real.log X) <
          Real.log N ^ C ∧
      2304 * (50000 * (1 + Real.log X)) ^ 2 < Real.log N ^ C := by
  let d := (2 : ℕ) ^ k
  let T := (2 : ℝ) ^ k * 72
  let B := 576 * (T + 2) * 2 ^ d + 2304 * (100000 : ℝ) ^ 2
  have hlog : ∀ᶠ N : ℕ in atTop, B + 2 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨(↑(d + 2 : ℕ) : ℝ), by positivity, ?_⟩
  filter_upwards [hlog] with N hN X A hx hx' ha ha'
  rw [Real.rpow_natCast]
  let L := Real.log N
  have hL : 1 ≤ L := by
    have : 0 ≤ B := by unfold B T; positivity
    unfold L; linarith
  have hxl : 1 + Real.log X ≤ 2 * L := by
    have : Real.log X ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hx')
    linarith
  have hal : 1 + Real.log A ≤ 2 * L := by
    have : Real.log A ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast ha')
    linarith
  have hlx : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hx)
  have hla : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast ha)
  have hLp : 0 < L := by linarith
  have hB : B < L := by unfold L; linarith
  have ht : 0 < T := by unfold T; positivity
  have hd : 1 ≤ d := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
  have hpow : 1 ≤ (2 * L) ^ d := one_le_pow₀ (by linarith)
  have hbound : B * L ^ (d + 1) < L ^ (d + 2) := by
    rw [show d + 2 = d + 1 + 1 by omega, pow_succ' L (d + 1)]
    exact mul_lt_mul_of_pos_right hB (by positivity)
  constructor
  · apply lt_of_le_of_lt _ hbound
    change 288 * (T * (1 + Real.log A) ^ d + 2) * _ ≤ _
    calc _ ≤ 288 * (T * (2 * L) ^ d + 2) * (2 * L) := by gcongr
      _ ≤ 288 * ((T + 2) * (2 * L) ^ d) * (2 * L) := by gcongr; linarith
      _ = 576 * (T + 2) * 2 ^ d * L ^ (d + 1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · apply lt_of_le_of_lt _ hbound
    calc _ ≤ 2304 * (50000 * (2 * L)) ^ 2 := by gcongr
      _ = 2304 * (100000 : ℝ) ^ 2 * L ^ 2 := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
        (pow_le_pow_right₀ hL (by omega)) (by positivity) (by positivity)

private noncomputable def gsum (n : ℕ) [NeZero n] (c : ℕ) :=
  ∑ x : ZMod n, stdAddChar ((c : ZMod n) * x ^ 2)

private lemma sum_blocks {T : Type*} [AddCommMonoid T] (m n : ℕ) (f : ℕ → T) :
    ∑ i ∈ range (m * n), f i = ∑ i ∈ range m, ∑ j ∈ range n, f (i + m * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ _ n, sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun _ _ => by rw [add_comm])

private lemma sum_zmod_cast {T : Type*} [AddCommMonoid T] (n : ℕ) [NeZero n]
    (f : ZMod n → T) : ∑ i : ZMod n, f i = ∑ i ∈ range n, f i := by
  apply sum_bij' (fun (i : ZMod n) _ => i.val) (fun (i : ℕ) _ => (i : ZMod n))
  · exact fun i _ => mem_range.mpr i.val_lt
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => natCast_zmod_val _
  · exact fun i hi => (val_natCast n _).trans (Nat.mod_eq_of_lt (mem_range.mp hi))
  · exact fun _ _ => by rw [natCast_zmod_val]

private lemma char_scale (m n t : ℕ) [NeZero m] [NeZero n] :
    stdAddChar (↑(n * t) : ZMod (m * n)) = stdAddChar (t : ZMod m) := by
  rw [← Int.cast_natCast, ← Int.cast_natCast t, stdAddChar_coe, stdAddChar_coe]
  have hm := NeZero.pos m
  have hn := NeZero.pos n
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply congrArg Complex.exp; push_cast; field_simp

private lemma char_scale_eq (m n t : ℕ) [NeZero m] [NeZero n] {l : ℕ} [NeZero l] (h : l = m * n) :
    stdAddChar (↑(n * t) : ZMod l) = stdAddChar (t : ZMod m) := by
  subst l; exact char_scale m n t

private lemma gsum_scale (m n c : ℕ) [NeZero m] [NeZero n] :
    gsum (m * n) (n * c) = n * gsum m c := by
  simp only [gsum, sum_zmod_cast]
  rw [sum_blocks]
  have he (i j : ℕ) : stdAddChar ((↑(n * c) : ZMod (m * n)) * (↑(i + m * j) : ZMod (m * n)) ^ 2) =
      stdAddChar ((c : ZMod m) * (i : ZMod m) ^ 2) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, mul_assoc, char_scale, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul, add_zero]
  simp_rw [he, sum_const, card_range, nsmul_eq_mul, Finset.mul_sum]

private lemma gsum_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (c : ℕ) :
    gsum (m * n) c = gsum m (c * n) * gsum n (c * m) := by
  let F (p : ZMod m × ZMod n) : ZMod (m * n) := n * (p.1.val : ZMod (m * n)) + m * p.2.val
  have hmod (p : ZMod m × ZMod n) : chineseRemainder h (F p) =
      ((n : ZMod m) * p.1, (m : ZMod n) * p.2) := by
    simp only [F, map_add, map_mul, map_natCast, Prod.ext_iff, Prod.fst_add, Prod.fst_mul,
      Prod.snd_add, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, natCast_zmod_val,
      natCast_self, zero_mul, add_zero, zero_add, and_self]
  have hi : Function.Injective F := by
    intro p q hp
    have := congrArg (chineseRemainder h) hp
    rw [hmod, hmod, Prod.mk.injEq] at this
    exact Prod.ext (((isUnit_iff_coprime _ _).mpr h.symm).mul_left_cancel this.1)
      (((isUnit_iff_coprime _ _).mpr h).mul_left_cancel this.2)
  have hb : Function.Bijective F :=
    (Fintype.bijective_iff_injective_and_card F).mpr ⟨hi, by simp [ZMod.card]⟩
  unfold gsum
  rw [← Equiv.sum_comp (Equiv.ofBijective _ hb), Fintype.sum_prod_type, Fintype.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change stdAddChar ((c : ZMod (m * n)) * F (i, j) ^ 2) = _
  have h₀ : (m : ZMod (m * n)) * n = 0 := by rw [← Nat.cast_mul, natCast_self]
  have h₁ := char_scale m n (c * n * i.val ^ 2)
  have h₂ : stdAddChar (↑(m * (c * m * j.val ^ 2)) : ZMod (m * n)) =
      stdAddChar (↑(c * m * j.val ^ 2) : ZMod n) := char_scale_eq n m _ (mul_comm m n)
  push_cast at h₁ h₂ ⊢
  simp only [natCast_zmod_val] at h₁ h₂
  rw [← h₁, ← h₂, ← AddChar.map_add_eq_mul]
  congr 1; dsimp [F]
  linear_combination 2 * (c : ZMod (m * n)) * i.val * j.val * h₀

private lemma prime_gsum_char {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {c : ℕ} (hc : c.Coprime p) :
    gsum p c = ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℂ) * stdAddChar ((c : ZMod p) * y) := by
  have hunit := (isUnit_iff_coprime _ _).mpr hc
  have hsum : ∑ y : ZMod p, stdAddChar ((c : ZMod p) * y) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p hunit.ne_zero)
  unfold gsum
  rw [← sum_fiberwise univ (fun x : ZMod p => x ^ 2), ← add_zero (∑ y : ZMod p, _ * _),
    ← hsum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have h := quadraticChar_card_sqrts (F := ZMod p) (by rwa [ringChar_zmod_n]) y
  have h' : (↑((univ.filter fun x : ZMod p => x ^ 2 = y).card) : ℂ) =
      (quadraticChar (ZMod p) y : ℂ) + 1 := by
    have hset : {x : ZMod p | x ^ 2 = y}.toFinset = univ.filter (fun x => x ^ 2 = y) := by ext; simp
    rw [hset] at h; exact_mod_cast h
  rw [sum_congr rfl (fun x hx => congrArg (fun w => stdAddChar ((c : ZMod p) * w))
    (mem_filter.mp hx).2), sum_const, nsmul_eq_mul, h', add_mul, one_mul]

private lemma gsum_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {c j : ℕ}
    (hc : c.Coprime p) (hj : j.Coprime p) :
    (jacobiSym j p : ℂ) * gsum p (c * j) = gsum p c := by
  rw [prime_gsum_char hp (Nat.coprime_mul_iff_left.mpr ⟨hc, hj⟩), prime_gsum_char hp hc,
    ← jacobiSym.legendreSym.to_jacobiSym, Finset.mul_sum]
  obtain ⟨v, hv⟩ := (isUnit_iff_coprime j p).mpr hj
  conv_rhs => rw [← Equiv.sum_comp (v.mulLeft)]
  refine sum_congr rfl fun y _ => ?_
  change _ = (quadraticChar (ZMod p) ((v : ZMod p) * y) : ℂ) *
    stdAddChar ((c : ZMod p) * ((v : ZMod p) * y))
  rw [hv, map_mul (quadraticChar _), Int.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  simp [legendreSym]

private lemma gsum_remove_sq {r p c : ℕ} [NeZero r] [Fact p.Prime] (hp : p ≠ 2)
    (hc : c.Coprime p) : gsum (r * p * p) c = p * gsum r c := by
  have hpr := Fact.out (p := p.Prime)
  have hp0 := hpr.pos
  have h2 : IsUnit (2 : ZMod p) := by
    simpa using (isUnit_iff_coprime 2 p).mpr
      (hpr.coprime_iff_not_dvd.mpr (fun h =>
        hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h))).symm
  have hu := (isUnit_iff_coprime _ _).mpr hc
  have hvan : ((r : ZMod (r * p * p)) * p) * p = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, natCast_self]
  have hshift (i j : ℕ) :
      stdAddChar ((c : ZMod (r * p * p)) * (↑(i + r * p * j) : ZMod (r * p * p)) ^ 2) =
        stdAddChar ((c : ZMod (r * p * p)) * (i : ZMod (r * p * p)) ^ 2) *
          stdAddChar (2 * (c : ZMod p) * (i : ZMod p) * (j : ZMod p)) := by
    have h := char_scale_eq p (r * p) (2 * c * i * j) (mul_comm (r * p) p)
    push_cast at h ⊢
    rw [← h, ← AddChar.map_add_eq_mul]
    congr 1
    linear_combination (c : ZMod (r * p * p)) * r * j ^ 2 * hvan
  have hsum (i : ℕ) : (∑ j ∈ range p, stdAddChar (2 * (c : ZMod p) * (i : ZMod p) * (j : ZMod p))) =
      if p ∣ i then (p : ℂ) else 0 := by
    rw [← sum_zmod_cast p (fun y => stdAddChar (2 * (c : ZMod p) * (i : ZMod p) * y))]
    by_cases hi : p ∣ i
    · simp [(natCast_eq_zero_iff _ _).mpr hi, hi, ZMod.card]
    rw [ite_eq_right hi]
    have hne : 2 * (c : ZMod p) * i ≠ 0 := (h2.mul hu).mul_right_eq_zero.not.mpr
      (mt (natCast_eq_zero_iff _ _).mp hi)
    exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p hne)
  unfold gsum
  rw [sum_zmod_cast, sum_blocks (r * p) p, sum_zmod_cast]
  simp_rw [hshift, ← Finset.mul_sum, hsum, mul_ite, mul_zero, ← sum_filter]
  rw [Finset.mul_sum]
  apply sum_bij' (fun i _ => i / p) (fun i _ => p * i)
  · intro i hi; exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp0).mpr
      (mem_range.mp (mem_filter.mp hi).1))
  · intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
    rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) hp0
  · intro i hi; exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro i hi; exact Nat.mul_div_cancel_left i hp0
  · intro i hi
    have h := char_scale_eq r (p * p) (c * (i / p) ^ 2) (mul_assoc r p p)
    rw [show p * p * (c * (i / p) ^ 2) = c * i ^ 2 by
      rw [show p * p * (c * (i / p) ^ 2) = c * (p * (i / p)) ^ 2 by ring,
        Nat.mul_div_cancel' (mem_filter.mp hi).2]] at h
    push_cast at h
    rw [mul_comm, h]

private lemma unit_gsum_odd_prime {p c j : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (e : ℕ)
    (hc : c.Coprime p) (hj : j.Coprime p) :
    (jacobiSym j (p ^ e) : ℂ) * gsum (p ^ e) (c * j) = gsum (p ^ e) c := by
  induction e using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero, jacobiSym.one_right, Int.cast_one, one_mul, gsum]
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact sum_congr rfl fun _ _ => congrArg stdAddChar (Subsingleton.elim _ _)
  | one => simpa using gsum_prime hp2 hc hj
  | more e ih _ =>
    have hs : (jacobiSym j p) ^ 2 = 1 :=
      jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hj)
    simp only [pow_succ p (e + 1), pow_succ p e]
    rw [gsum_remove_sq hp2 (Nat.coprime_mul_iff_left.mpr ⟨hc, hj⟩),
      gsum_remove_sq hp2 hc, jacobiSym.mul_right, jacobiSym.mul_right, mul_assoc, ← sq, hs,
      mul_one, mul_left_comm, ih]

private lemma lift_odd_square {j k : ℕ} (hj : Odd j) (he : j ≡ k [MOD 8]) (e : ℕ) :
    ∃ x : ℕ, Odd x ∧ j * x ^ 2 ≡ k [MOD 2 ^ e] := by
  induction e with
  | zero => exact ⟨1, odd_one, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ e ih =>
    by_cases h : e < 3
    · refine ⟨1, odd_one, ?_⟩
      rw [one_pow, mul_one]
      exact he.of_dvd (pow_dvd_pow 2 (show e + 1 ≤ 3 by omega))
    obtain ⟨x, hx, hxx⟩ := ih
    let t := 2 ^ (e - 1)
    have he2 : 2 * t = 2 ^ e := by unfold t; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h4 : 4 ∣ t := pow_dvd_pow 2 (show 2 ≤ e - 1 by omega)
    have hs : 2 ^ (e + 1) ∣ t ^ 2 := by
      rw [pow_succ, ← he2, sq, show 2 * t * 2 = 4 * t by ring]
      exact mul_dvd_mul_right h4 t
    have hmod : j * (x + t) ^ 2 ≡ j * x ^ 2 + 2 ^ e [MOD 2 ^ (e + 1)] := by
      obtain ⟨m, hm⟩ := hj.mul hx
      have hmul : j * (x + t) ^ 2 = j * x ^ 2 + 2 ^ e + (2 ^ (e + 1) * m + j * t ^ 2) := by
        rw [pow_succ 2 e, ← he2]
        linear_combination 2 * t * hm
      rw [hmul]
      have hh : 2 ^ (e + 1) ∣ 2 ^ (e + 1) * m + j * t ^ 2 :=
        dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hs j)
      exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr hh) |>.trans (by rw [add_zero])
    by_cases hgood : j * x ^ 2 ≡ k [MOD 2 ^ (e + 1)]
    · exact ⟨x, hx, hgood⟩
    have hte : Even t := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
    refine ⟨x + t, hx.add_even hte, hmod.trans ?_⟩
    rw [Nat.modEq_iff_dvd] at hxx hgood ⊢
    obtain ⟨d, hd⟩ := hxx
    have hodd : ¬ 2 ∣ d := fun h2 => hgood (by
      rw [hd, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; exact mul_dvd_mul_left _ h2)
    have hdiv : (2 : ℤ) ∣ d - 1 := by omega
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ← sub_sub, hd, ← mul_sub_one]
    exact mul_dvd_mul_left _ hdiv

private lemma gsum_two_power (e c j k : ℕ) (hj : Odd j) (he : j ≡ k [MOD 8]) :
    gsum (2 ^ e) (c * j) = gsum (2 ^ e) (c * k) := by
  obtain ⟨x, hx, hxe⟩ := lift_odd_square hj he e
  obtain ⟨v, hv⟩ := (isUnit_iff_coprime _ _).mpr ((Nat.coprime_two_right.mpr hx).pow_right e)
  have heq := (natCast_eq_natCast_iff _ _ (2 ^ e)).mpr hxe
  unfold gsum
  rw [← Equiv.sum_comp v.mulLeft]
  refine sum_congr rfl fun i _ => ?_
  change stdAddChar ((↑(c * j) : ZMod (2 ^ e)) * ((v : ZMod (2 ^ e)) * i) ^ 2) = _
  rw [hv, Nat.cast_mul, Nat.cast_mul, ← heq, Nat.cast_mul, Nat.cast_pow, mul_pow]
  congr 1; ring

private lemma gsum_unit_rule (n : ℕ) [hn : NeZero n] {c j k : ℕ} (hc : c.Coprime n)
    (hj : j.Coprime n) (hk : k.Coprime n) (he : j ≡ k [MOD 8]) :
    (jacobiSym j n : ℂ) * gsum n (c * j) = (jacobiSym k n : ℂ) * gsum n (c * k) := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing c hn with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | one =>
    simp only [jacobiSym.one_right, Int.cast_one, one_mul, gsum]
    exact sum_congr rfl fun _ _ => congrArg stdAddChar (Subsingleton.elim _ _)
  | prime_pow p e hp he0 =>
    have hp' : p ∣ p ^ e := dvd_pow_self p he0.ne'
    have hcp := hc.of_dvd_right hp'
    have hjp := hj.of_dvd_right hp'
    have hkp := hk.of_dvd_right hp'
    by_cases hp2 : p = 2
    · subst p
      have hj' := Nat.coprime_two_right.mp hjp
      have hk' := Nat.coprime_two_right.mp hkp
      have hjk : jacobiSym j (2 ^ e) = jacobiSym k (2 ^ e) := by
        have ht : jacobiSym j 2 = jacobiSym k 2 := by
          apply jacobiSym.mod_left'
          have := he.of_dvd (show 2 ∣ 8 by decide)
          unfold Nat.ModEq at this; omega
        clear hp' hc hj hk he0 hcp hn
        induction e with
        | zero => simp
        | succ e ih => rw [pow_succ, jacobiSym.mul_right, jacobiSym.mul_right, ih, ht]
      rw [hjk, gsum_two_power e c j k hj' he]
    have : Fact p.Prime := ⟨hp⟩
    exact (unit_gsum_odd_prime hp2 e hcp hjp).trans (unit_gsum_odd_prime hp2 e hcp hkp).symm
  | coprime a b ha hb hab iha ihb =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨hca, hcb⟩ := Nat.coprime_mul_iff_right.mp hc
    obtain ⟨hja, hjb⟩ := Nat.coprime_mul_iff_right.mp hj
    obtain ⟨hka, hkb⟩ := Nat.coprime_mul_iff_right.mp hk
    have h1 := iha (c := c * b) (Nat.coprime_mul_iff_left.mpr ⟨hca, hab.symm⟩) hja hka
    have h2 := ihb (c := c * a) (Nat.coprime_mul_iff_left.mpr ⟨hcb, hab⟩) hjb hkb
    rw [gsum_crt hab, gsum_crt hab, jacobiSym.mul_right, jacobiSym.mul_right, Int.cast_mul,
      Int.cast_mul, mul_right_comm c j b, mul_right_comm c j a,
      mul_right_comm c k b, mul_right_comm c k a, mul_mul_mul_comm, h1, h2, mul_mul_mul_comm]

private lemma gsum_norm {n c : ℕ} [NeZero n] (hc : c.Coprime n) :
    ‖gsum n c‖ ^ 2 ≤ 2 * (n : ℝ) := by
  have h := quadratic_shift_moment (Q := n) (R := n) le_rfl
    ((isUnit_iff_coprime c n).mpr hc) (h := 1) one_ne_zero
  have hconst (x : ZMod n) :
      (∑ j ∈ range n, stdAddChar ((↑(1 : ℤ) : ZMod n) * (c : ZMod n) * (x + (j : ZMod n)) ^ 2)) =
        gsum n c := by
    simp only [Int.cast_one, one_mul]
    rw [← sum_zmod_cast n (fun j => stdAddChar ((c : ZMod n) * (x + j) ^ 2))]
    exact Equiv.sum_comp (Equiv.addLeft x) (fun j => stdAddChar ((c : ZMod n) * j ^ 2))
  simp_rw [hconst, sum_const, nsmul_eq_mul, card_univ, ZMod.card, Int.natAbs_one,
    Nat.cast_one, mul_one] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast NeZero.pos n)

private noncomputable def jFourier (n : ℕ) [NeZero n] (c : ℕ) :=
  ∑ i ∈ range n, (jacobiSym i n : ℂ) * stdAddChar (↑(c * i) : ZMod n)

private lemma jacobi_norm (n i : ℕ) : ‖(jacobiSym i n : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy i n with h|h|h <;> simp [h]

private lemma prime_jFourier {p : ℕ} [Fact p.Prime] (c : ℕ) :
    ‖jFourier p c‖ ^ 2 ≤ 2 * (p : ℝ) := by
  by_cases hp : p = 2
  · have hb : ‖jFourier p c‖ ≤ (p : ℝ) := by
      unfold jFourier
      have h (i : ℕ) (_ : i ∈ range p) :
          ‖(jacobiSym i p : ℂ) * stdAddChar (↑(c * i) : ZMod p)‖ ≤ 1 := by
        rw [norm_mul, norm_char, mul_one]; exact jacobi_norm p i
      simpa using norm_sum_le_of_le (range p) h
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by norm_num [hp])
  have he : jFourier p c = ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℂ) *
      stdAddChar ((c : ZMod p) * y) := by
    rw [sum_zmod_cast]; unfold jFourier
    refine sum_congr rfl fun i _ => ?_
    rw [← jacobiSym.legendreSym.to_jacobiSym, Nat.cast_mul]; simp [legendreSym]
  rw [he]
  by_cases h : c.Coprime p
  · rw [← prime_gsum_char hp h]; exact gsum_norm h
  have hp' := Fact.out (p := p.Prime)
  have hd : p ∣ c := by by_contra hn; exact h (hp'.coprime_iff_not_dvd.mpr hn).symm
  have hz : (c : ZMod p) = 0 := (natCast_eq_zero_iff _ _).mpr hd
  have hsum := quadraticChar_sum_zero (F := ZMod p) (by rwa [ringChar_zmod_n])
  simp only [hz, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Int.cast_sum, hsum]
  simp

private lemma jacobi_product {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (c : ℕ) :
    ‖jFourier (m * n) c‖ ≤ ‖jFourier m c‖ * ‖jFourier n c‖ := by
  let f (i : ℕ × ℕ) := (n * i.1 + m * i.2) % (m * n)
  let S := range m ×ˢ range n
  have hm := NeZero.pos m
  have hn := NeZero.pos n
  have hm₁ (i : ℕ × ℕ) : f i ≡ n * i.1 [MOD m] :=
    ((Nat.mod_modEq _ (m * n)).of_dvd (dvd_mul_right _ _)).trans
      ((Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
        |>.trans (by rw [add_zero]))
  have hm₂ (i : ℕ × ℕ) : f i ≡ m * i.2 [MOD n] :=
    ((Nat.mod_modEq _ (m * n)).of_dvd (dvd_mul_left _ _)).trans
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).add (Nat.ModEq.refl _)
        |>.trans (by rw [zero_add]))
  have hbi : range (m * n) = S.image f := by
    symm
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ =>
      mem_range.mpr (Nat.mod_lt _ (by positivity))) ?_
    have hi : Set.InjOn f (↑S) := by
      intro i hi j hj he
      simp only [S, mem_coe, mem_product, mem_range] at hi hj
      have h1 := (hm₁ i).symm.trans (he ▸ hm₁ j : f i ≡ n * j.1 [MOD m])
      have h2 := (hm₂ i).symm.trans (he ▸ hm₂ j : f i ≡ m * j.2 [MOD n])
      exact Prod.ext ((h1.cancel_left_of_coprime h).eq_of_lt_of_lt hi.1 hj.1)
        ((h2.cancel_left_of_coprime h.symm).eq_of_lt_of_lt hi.2 hj.2)
    rw [card_image_iff.mpr hi]; simp [S]
  have hi : Set.InjOn f (↑S) := card_image_iff.mp (by rw [← hbi]; simp [S])
  have hjs (i : ℕ × ℕ) : (jacobiSym (f i) (m * n) : ℂ) =
      (jacobiSym n m : ℂ) * (jacobiSym m n : ℂ) *
        ((jacobiSym i.1 m : ℂ) * (jacobiSym i.2 n : ℂ)) := by
    have hj₁ : jacobiSym (f i) m = jacobiSym (↑(n * i.1) : ℤ) m := by
      apply jacobiSym.mod_left'
      exact_mod_cast (hm₁ i : f i % m = n * i.1 % m)
    have hj₂ : jacobiSym (f i) n = jacobiSym (↑(m * i.2) : ℤ) n := by
      apply jacobiSym.mod_left'
      exact_mod_cast (hm₂ i : f i % n = m * i.2 % n)
    rw [jacobiSym.mul_right, hj₁, hj₂, Nat.cast_mul, Nat.cast_mul, jacobiSym.mul_left,
      jacobiSym.mul_left, Int.cast_mul, Int.cast_mul, Int.cast_mul]; ring
  have hch (i : ℕ × ℕ) : stdAddChar (↑(c * f i) : ZMod (m * n)) =
      stdAddChar (↑(c * i.1) : ZMod m) * stdAddChar (↑(c * i.2) : ZMod n) := by
    have hf : (f i : ZMod (m * n)) = ↑(n * i.1 + m * i.2) :=
      (natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
    rw [← char_scale m n (c * i.1), ← char_scale_eq n m (c * i.2) (mul_comm m n),
      ← AddChar.map_add_eq_mul, Nat.cast_mul, hf]
    congr 1; push_cast; ring
  have he : jFourier (m * n) c = (jacobiSym n m : ℂ) * (jacobiSym m n : ℂ) *
      (jFourier m c * jFourier n c) := by
    unfold jFourier
    rw [hbi, sum_image hi, sum_mul_sum, ← sum_product', Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hjs, hch]; ring
  rw [he, norm_mul, norm_mul, norm_mul]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (norm_nonneg _)
    (jacobi_norm _ _)).trans (jacobi_norm _ _))

private lemma jFourier_triv (n : ℕ) [NeZero n] (c : ℕ) : ‖jFourier n c‖ ≤ n := by
  have h (i : ℕ) (_ : i ∈ range n) :
      ‖(jacobiSym i n : ℂ) * stdAddChar (↑(c * i) : ZMod n)‖ ≤ 1 := by
    rw [norm_mul, norm_char, mul_one]; exact jacobi_norm _ _
  simpa [jFourier] using norm_sum_le_of_le _ h

private lemma jacobi_factor (n : ℕ) [NeZero n] (i j : ℕ) :
    jacobiSym i (n ^ (2 * j + 1)) = jacobiSym i n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega,
      pow_succ n (2 * j + 1 + 1), pow_succ n (2 * j + 1),
      jacobiSym.mul_right, jacobiSym.mul_right, ih]
    rcases jacobiSym.trichotomy i n with h | h | h <;> simp [h]

private lemma jFourier_prime_odd {p : ℕ} [Fact p.Prime] (c j : ℕ) :
    ‖jFourier (p ^ (2 * j + 1)) c‖ ^ 2 ≤
        2 * (↑(p ^ (2 * j + 1) : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ) ^ 2 := by
  let m := p ^ (2 * j)
  have hm : 0 < m := pow_pos (NeZero.pos p) _
  have : NeZero m := ⟨hm.ne'⟩
  have ht : p ^ (2 * j + 1) = p * m := pow_succ' p _
  have hj (i l : ℕ) : jacobiSym (↑(i + p * l) : ℤ) (p * m) = jacobiSym i p := by
    rw [← ht, jacobi_factor]
    exact jacobiSym.mod_left' (by push_cast; simp [Int.add_mul_emod_self_left])
  have hsc : ‖jFourier (p * m) c‖ ^ 2 ≤ (m : ℝ) ^ 2 * (2 * p) := by
    unfold jFourier
    rw [sum_blocks]
    have hchar (i l : ℕ) : stdAddChar (↑(c * (i + p * l)) : ZMod (p * m)) =
        stdAddChar (↑(c * i) : ZMod (p * m)) * stdAddChar (↑(c * p) : ZMod (p * m)) ^ l := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; push_cast; ring
    simp_rw [hj, hchar, ← mul_assoc, ← Finset.mul_sum]
    have hrefold : (∑ l ∈ range m, stdAddChar (↑(c * p) : ZMod (p * m)) ^ l) =
        kernelSum (↑(c * p) : ZMod (p * m)) m := rfl
    simp_rw [hrefold]
    by_cases h : m ∣ c
    · obtain ⟨a, rfl⟩ := h
      have h0 : (↑(m * a * p) : ZMod (p * m)) = 0 := by
        rw [natCast_eq_zero_iff]; exact ⟨a, by ring⟩
      have h1 (i : ℕ) : stdAddChar (↑(m * a * i) : ZMod (p * m)) =
          stdAddChar (↑(a * i) : ZMod p) := by
        rw [mul_assoc, char_scale]
      simp_rw [h0, h1, kernelSum, AddChar.map_zero_eq_one, one_pow, sum_const, card_range,
        nsmul_eq_mul, mul_one, ← Finset.sum_mul]
      rw [norm_mul, Complex.norm_natCast, mul_pow, mul_comm]
      rw [mul_assoc ((m : ℝ) ^ 2) 2]
      exact mul_le_mul_of_nonneg_left (prime_jFourier (p := p) a) (sq_nonneg (m : ℝ))
    · have hw : (↑(c * p) : ZMod (p * m)) ≠ 0 := by
        rwa [Ne, natCast_eq_zero_iff, mul_comm c p, Nat.mul_dvd_mul_iff_left (NeZero.pos p)]
      have hne : stdAddChar (↑(c * p) : ZMod (p * m)) ≠ 1 :=
        mt ((isPrimitive_stdAddChar _).zmod_char_eq_one_iff _ _).mp hw
      have hzero : kernelSum (↑(c * p) : ZMod (p * m)) m = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
        rw [kernelSum, geom_sum_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← Nat.cast_mul,
          show m * (c * p) = p * m * c by ring, Nat.cast_mul, natCast_self, zero_mul,
          AddChar.map_zero_eq_one, sub_self]
      simp only [hzero, mul_zero, sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]; positivity
  have he : ∀ n : ℕ, ∀ [NeZero n], n = p * m → ‖jFourier n c‖ ^ 2 ≤ (m : ℝ) ^ 2 * (2 * p) := by
    intro n _ hn; subst n; exact hsc
  refine (he _ ht).trans_eq ?_
  rw [ht, Nat.cast_mul, show m = (p ^ j) ^ 2 by unfold m; rw [← pow_mul, mul_comm j 2],
    Nat.cast_pow]
  ring

private lemma jFourier_bound (n : ℕ) [hn : NeZero n] (c : ℕ) :
    ∃ s : ℕ, s ^ 2 ∣ n ∧ ‖jFourier n c‖ ^ 2 ≤ (tau n : ℝ) * n * (s : ℝ) ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing hn with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | one =>
    refine ⟨1, by simp, ?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (jFourier_triv 1 c) 2).trans (by simp [tau])
  | prime_pow p e hp he =>
    have : Fact p.Prime := ⟨hp⟩
    have hne : 1 ≠ p ^ e := ne_of_lt (one_lt_pow₀ hp.one_lt he.ne')
    have ht : 2 ≤ tau (p ^ e) := by
      have hsub : ({1, p ^ e} : Finset ℕ) ⊆ (p ^ e).divisors := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl|rfl <;> simp [Nat.mem_divisors, hp.ne_zero]
      simpa [hne, tau] using card_le_card hsub
    have ht' : 2 ≤ (tau (p ^ e) : ℝ) := by exact_mod_cast ht
    rcases Nat.even_or_odd e with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨p ^ j, by rw [← pow_mul, mul_two, ← hj], ?_⟩
      have h : ((p ^ j : ℕ) : ℝ) ^ 2 = (↑(p ^ e) : ℝ) := by
        rw [← Nat.cast_pow, ← pow_mul, mul_two, ← hj]
      rw [h]
      refine (pow_le_pow_left₀ (norm_nonneg _) (jFourier_triv _ _) _).trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by linarith))
        (by positivity)
    · subst e
      refine ⟨p ^ j, by rw [← pow_mul]; exact pow_dvd_pow _ (by omega), ?_⟩
      exact (jFourier_prime_odd c j).trans (by gcongr)
  | coprime a b ha hb hab iha ihb =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨x, hx, hu⟩ := iha
    obtain ⟨y, hy, hv⟩ := ihb
    refine ⟨x * y, by rw [mul_pow]; exact mul_dvd_mul hx hy, ?_⟩
    have h := pow_le_pow_left₀ (norm_nonneg _) (jacobi_product hab c) 2
    rw [mul_pow] at h
    refine (h.trans (mul_le_mul hu hv (sq_nonneg _) (by positivity))).trans_eq ?_
    have ht : tau (a * b) = tau a * tau b := hab.card_divisors_mul
    rw [ht]; push_cast; ring

variable {q : ℕ} [NeZero q]

private lemma close_to_root {n : ℕ} [NeZero n] (x : ZMod q) :
    ∃ c : ℕ, ∀ i ≤ n,
      ‖stdAddChar x ^ i - stdAddChar (↑(c * i) : ZMod n)‖ ≤ 4 * ‖stdAddChar x ^ n - 1‖ := by
  let t := n • x
  let j := t.valMinAbs
  have hd : (q : ℤ) ∣ (n : ℤ) * x.val - j := by
    rw [← intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, natCast_zmod_val, show (j : ZMod q) = t from coe_valMinAbs t]
    unfold t; rw [nsmul_eq_mul, sub_self]
  obtain ⟨k, hk⟩ := hd
  let c := (k : ZMod n).val
  have hc : (c : ZMod n) = k := natCast_zmod_val _
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  refine ⟨c, fun i hi => ?_⟩
  let z := 2 * (Real.pi : ℂ) * Complex.I * j * i / (q * (n : ℂ))
  have heq : stdAddChar x ^ i = stdAddChar (↑(c * i) : ZMod n) * Complex.exp z := by
    have h1 : stdAddChar x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * x.val / q) := by
      simpa using (stdAddChar_coe (N := q) (x.val : ℤ))
    rw [h1, Nat.cast_mul, hc, ← Int.cast_natCast i, ← Int.cast_mul, stdAddChar_coe,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    apply congrArg Complex.exp
    have hk' : (n : ℂ) * x.val - (j : ℂ) = q * (k : ℂ) := by exact_mod_cast hk
    dsimp [z]
    push_cast; field_simp
    linear_combination (i : ℂ) * hk'
  have hbound : ‖z‖ ≤ 2 * ‖stdAddChar x ^ n - 1‖ := by
    have h := char_bound t
    change 4 * (j.natAbs : ℝ) ≤ q * ‖stdAddChar (n • x) - 1‖ at h
    rw [AddChar.map_nsmul_eq_pow] at h
    unfold z
    simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
      Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * 4 * |(j : ℝ)| * n := by
          gcongr; exact Real.pi_le_four
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h hn.le]
  by_cases hz : ‖z‖ ≤ 1
  · rw [heq, ← mul_sub_one, norm_mul, norm_char, one_mul]
    linarith only [Complex.norm_exp_sub_one_le hz, hbound]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_char, norm_char, one_pow]
    linarith

private lemma twisted_jacobi {n : ℕ} [NeZero n] (x : ZMod q) (M : ℕ) :
    ∃ s : ℕ, s ^ 2 ∣ n ∧
      ‖∑ i ∈ range M, (jacobiSym i n : ℂ) * stdAddChar x ^ i‖ ≤
        M / (n : ℝ) * Real.sqrt ((tau n : ℝ) * n) * s + 9 * n := by
  obtain ⟨c, hc⟩ := close_to_root (n := n) x
  obtain ⟨s, hs, hs'⟩ := jFourier_bound n c
  refine ⟨s, hs, ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hu : ‖jFourier n c‖ ≤ Real.sqrt ((tau n : ℝ) * n) * s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hs'
  let f (i : ℕ) := (jacobiSym i n : ℂ) * stdAddChar x ^ i
  let z := stdAddChar x ^ n
  have hdiff : ‖(∑ i ∈ range n, f i) - jFourier n c‖ ≤ n * (4 * ‖z - 1‖) := by
    unfold jFourier
    rw [← sum_sub_distrib]
    have hd (i : ℕ) (hi : i ∈ range n) :
        ‖f i - (jacobiSym i n : ℂ) * stdAddChar (↑(c * i) : ZMod n)‖ ≤ 4 * ‖z - 1‖ := by
      unfold f; rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (jacobi_norm _ _)).trans
        (hc i (mem_range.mp hi).le)
    simpa using norm_sum_le_of_le _ hd
  let B := M / n
  have hz : ‖z‖ = 1 := by simp [z]
  let U := ∑ j ∈ range B, z ^ j
  have hU : ‖U‖ ≤ M / (n : ℝ) := by
    apply (norm_sum_le _ _).trans
    simp only [norm_pow, hz, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [le_div_iff₀ hn]; exact_mod_cast Nat.div_mul_le_self M n
  have hU' : ‖U‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    apply (norm_sub_le _ _).trans
    simp [hz]; norm_num
  have hmul : (∑ i ∈ range (n * B), f i) = U * ∑ i ∈ range n, f i := by
    rw [sum_blocks, mul_comm, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold U
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have he : jacobiSym (↑(i + n * j) : ℤ) n = jacobiSym i n :=
      jacobiSym.mod_left' (by push_cast; simp [Int.add_mul_emod_self_left])
    simp only [f, he, z, pow_add, pow_mul, mul_assoc]
  have hrest : ‖∑ i ∈ range (M%n), f (n * B + i)‖ ≤ (n : ℝ) := by
    apply (norm_sum_le _ _).trans
    have hf (i : ℕ) (_ : i ∈ range (M%n)) : ‖f (n * B + i)‖ ≤ 1 := by
      simp only [f, norm_mul, norm_pow, norm_char, one_pow, mul_one]; exact jacobi_norm _ _
    refine (sum_le_sum hf).trans ?_
    simpa using (Nat.mod_lt M (NeZero.pos n)).le
  change ‖∑ i ∈ range M, f i‖ ≤ _
  have he : ∑ i ∈ range M, f i = ∑ i ∈ range (n * B + M%n), f i := by
    rw [show n * B + M%n = M from Nat.div_add_mod _ _]
  rw [he, sum_range_add, hmul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hd := (norm_sub_norm_le _ _).trans hdiff
  linarith only [mul_le_mul_of_nonneg_left hd (norm_nonneg U), mul_le_mul hU hu (norm_nonneg _)
    (by positivity), mul_le_mul_of_nonneg_right hU' hn.le, hrest]

private def sqPart (n : ℕ) := Nat.findGreatest (fun s => s ^ 2 ∣ n) n

private lemma sqPart_ge {n s : ℕ} (hn : 0 < n) (h : s ^ 2 ∣ n) : s ≤ sqPart n :=
  Nat.le_findGreatest ((Nat.le_self_pow (by decide : 2 ≠ 0) s).trans (Nat.le_of_dvd hn h)) h

private lemma sqPart_prop {n : ℕ} (hn : 0 < n) : 0 < sqPart n ∧ sqPart n ^ 2 ∣ n := by
  have h : 1 ^ 2 ∣ n := by simp
  exact ⟨sqPart_ge hn h, Nat.findGreatest_spec (P := fun s => s ^ 2 ∣ n) hn h⟩

private lemma tau_pos {n : ℕ} (hn : 0 < n) : 1 ≤ tau n :=
  card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩

private noncomputable def jMass (n : ℕ) : ℝ := tauWeight 1 n * sqPart n

private lemma jMass_nonneg (n : ℕ) : 0 ≤ jMass n := by unfold jMass tauWeight; positivity

private lemma jMass_total (N : ℕ) :
    ∑ n ∈ Icc 1 N, (tau n : ℝ) * jMass n ≤ (1 + Real.log N) ^ 20 := by
  let S := Icc 1 N
  let F (n : ℕ) := (sqPart n, n / sqPart n ^ 2)
  have he (n : ℕ) (hn : n ∈ S) : (F n).1 ^ 2 * (F n).2 = n :=
    Nat.mul_div_cancel' (sqPart_prop (mem_Icc.mp hn).1).2
  have hs : S.image F ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    have he' := he _ hn
    obtain ⟨hn0, hn1⟩ := mem_Icc.mp hn
    have h1 : 0 < (F n).1 := (sqPart_prop hn0).1
    have h2 : 0 < (F n).2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at he'; omega)
    have h3 : (F n).1 ^ 2 ≤ n := (Nat.le_mul_of_pos_right _ h2).trans_eq he'
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1, (Nat.le_self_pow (by decide) _).trans (h3.trans hn1)⟩,
      mem_Icc.mpr ⟨h2, (Nat.div_le_self n _).trans hn1⟩⟩
  have hi : Set.InjOn F (↑S) := fun n hn m hm h =>
    (he _ hn).symm.trans ((congrArg (fun p => p.1 ^ 2 * p.2) h).trans (he _ hm))
  have h : (∑ i ∈ S, tauWeight 4 i) * (∑ j ∈ S, tauWeight 2 j) ≤ (1 + Real.log N) ^ 20 := by
    rw [show 20 = 2 ^ 4 + 2 ^ 2 by decide, pow_add]
    exact mul_le_mul (tau_weight_bound _) (tau_weight_bound _) (by unfold tauWeight; positivity)
      (by rw [show (2 : ℕ) ^ 4 = 8 * 2 by decide, pow_mul]; positivity)
  rw [sum_mul_sum, ← sum_product'] at h
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
    (by intros; unfold tauWeight; positivity)).trans h)
  rw [sum_image hi]
  refine sum_le_sum fun n hn => ?_
  have h1 : 0 < (F n).1 := (sqPart_prop (mem_Icc.mp hn).1).1
  have hu : tau n ≤ tau (F n).1 ^ 2 * tau (F n).2 := by
    calc _ = tau ((F n).1 ^ 2 * (F n).2) := by rw [he n hn]
      _ ≤ _ := (tau_mul _ _).trans (Nat.mul_le_mul_right _ (by rw [sq, sq]; exact tau_mul _ _))
  have hu' : (tau n : ℝ) ≤ (tau (F n).1 : ℝ) ^ 2 * tau (F n).2 := by exact_mod_cast hu
  have hp : (0 : ℝ) < (F n).1 := by exact_mod_cast h1
  unfold jMass tauWeight
  rw [pow_one, show sqPart n = (F n).1 from rfl]
  calc _ ≤ ((tau (F n).1 : ℝ) ^ 2 * tau (F n).2) *
          (((tau (F n).1 : ℝ) ^ 2 * tau (F n).2) * (n : ℝ)⁻¹ * (F n).1) := by gcongr
    _ = _ := by
      have hh : (n : ℝ) = ((F n).1 : ℝ) ^ 2 * (F n).2 := by exact_mod_cast (he _ hn).symm
      rw [hh, mul_inv]; field_simp

private lemma jMass_pairs (D : ℕ) :
    ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, jMass (d * e) ≤ (1 + Real.log (D * D : ℕ)) ^ 20 := by
  let S := Icc 1 D ×ˢ Icc 1 D
  let f (p : ℕ × ℕ) := p.1 * p.2
  have hm (p : ℕ × ℕ) (hp : p ∈ S) : f p ∈ Icc 1 (D * D) := by
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [mem_Icc] at h1 h2
    exact mem_Icc.mpr ⟨Nat.mul_pos h1.1 h2.1, Nat.mul_le_mul h1.2 h2.2⟩
  have hc (n : ℕ) (hn : n ∈ Icc 1 (D * D)) : (S.filter fun p => f p = n).card ≤ tau n := by
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, (mem_filter.mp hp).2.symm⟩, hn0.ne'⟩
    · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
      change a = c at he; subst c
      have ha : 0 < a := (mem_Icc.mp (mem_product.mp (mem_filter.mp hab).1).1).1
      have hbd : a * b = a * d := (mem_filter.mp hab).2.trans (mem_filter.mp hcd).2.symm
      rw [Nat.eq_of_mul_eq_mul_left ha hbd]
  rw [← sum_product']
  change ∑ p ∈ S, jMass (f p) ≤ _
  rw [← sum_fiberwise_of_maps_to' hm]
  refine le_trans (sum_le_sum fun n hn => ?_) (jMass_total (D * D))
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc n hn) (jMass_nonneg _)

private lemma sum_linear_weight (f : ℕ → ℂ) (M : ℕ) {B : ℝ}
    (h : ∀ i ≤ M + 1, ‖∑ j ∈ range i, f j‖ ≤ B) :
    ‖∑ i ∈ Icc 1 M, (i : ℂ) * f i‖ ≤ M * (2 * B) := by
  have he : (∑ i ∈ Icc 1 M, (i : ℂ) * f i) =
      ∑ j ∈ range M, ((∑ i ∈ range (M + 1), f i) - ∑ i ∈ range (j + 1), f i) := by
    clear h
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
      conv_rhs => rw [sum_range_succ, sum_range_succ f (M + 1), add_sub_cancel_left]
      simp_rw [add_sub_right_comm (∑ i ∈ range (M + 1), f i) (f (M + 1)), sum_add_distrib,
        sum_const, card_range, nsmul_eq_mul]
      push_cast; ring
  rw [he]
  have hb (j : ℕ) (hj : j ∈ range M) :
      ‖(∑ i ∈ range (M + 1), f i) - ∑ i ∈ range (j + 1), f i‖ ≤ 2 * B := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h _ le_rfl)
      (h _ (by have := mem_range.mp hj; omega)))
  simpa using norm_sum_le_of_le _ hb

private lemma weighted_jacobi {n M K : ℕ} [NeZero n] (x : ZMod q)
    (hm : n * M ^ 2 ≤ K ^ 2) (hk : n ^ 2 ≤ K) :
    Real.sqrt n * ‖∑ j ∈ Icc 1 M, (j : ℂ) * ((jacobiSym j n : ℂ) * stdAddChar x ^ j)‖ ≤
      22 * (K : ℝ) ^ 2 * jMass n := by
  have hn := NeZero.pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 1 ≤ (tau n : ℝ) := by exact_mod_cast tau_pos hn
  have hs : 1 ≤ (sqPart n : ℝ) := by exact_mod_cast (sqPart_prop hn).1
  have hM : (n : ℝ) * M ^ 2 ≤ (K : ℝ) ^ 2 := by exact_mod_cast hm
  have hK : (n : ℝ) ^ 2 ≤ K := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos M with hz|hz
  · simp only [hz, show Icc (1 : ℕ) 0 = ∅ by simp, sum_empty, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (jMass_nonneg n)
  let B : ℝ := (2 * M) / (n : ℝ) * Real.sqrt ((tau n : ℝ) * n) * (sqPart n : ℝ) + 9 * n
  have hb (i : ℕ) (hi : i ≤ M + 1) :
      ‖∑ j ∈ range i, (jacobiSym j n : ℂ) * stdAddChar x ^ j‖ ≤ B := by
    obtain ⟨s, h1, h2⟩ := twisted_jacobi (n := n) x i
    refine h2.trans ?_
    unfold B
    have hle : (i : ℝ) ≤ 2 * M := by exact_mod_cast (show i ≤ 2 * M by omega)
    have := sqPart_ge hn h1
    gcongr
  have hroot : Real.sqrt n * M ≤ K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn'.le]; exact hM
  have hτ' : Real.sqrt (tau n) ≤ (tau n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  have h1 : Real.sqrt n * (M * (2 * ((2 * M) / (n : ℝ) * Real.sqrt ((tau n : ℝ) * n) * sqPart n))) ≤
      4 * (K : ℝ) ^ 2 * jMass n := by
    unfold jMass tauWeight
    rw [pow_one, Real.sqrt_mul (by positivity)]
    calc _ = 4 * ((n : ℝ) * M ^ 2) * (Real.sqrt (tau n) * (n : ℝ)⁻¹ * sqPart n) := by
          have h := Real.sq_sqrt hn'.le
          field_simp
          nlinarith only [h]
      _ ≤ _ := by gcongr
  have h2 : Real.sqrt n * (M * (2 * (9 * (n : ℝ)))) ≤ 18 * (K : ℝ) ^ 2 * jMass n := by
    have hlow : (n : ℝ)⁻¹ ≤ jMass n := by
      unfold jMass tauWeight
      rw [pow_one]
      exact (le_mul_of_one_le_left (by positivity) hτ).trans
        (le_mul_of_one_le_right (by positivity) hs)
    calc _ = 18 * (Real.sqrt n * M) * n := by ring
      _ ≤ 18 * K * n := by gcongr
      _ = 18 * K * (n : ℝ) ^ 2 * (n : ℝ)⁻¹ := by field_simp
      _ ≤ 18 * (K : ℝ) * K * jMass n := by gcongr
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_left (sum_linear_weight _ _ hb) (Real.sqrt_nonneg (n : ℝ))
  unfold B at h3
  linarith only [h1, h2, h3]

private noncomputable def twistTerm (K : ℕ) (w : ℕ → ℂ) (x : ℕ → ZMod q) (j d : ℕ) :=
  if j ≤ K / d then w d * ((jacobiSym j d : ℂ) * stdAddChar (x d) ^ j) else 0

private lemma cross_twist {K D : ℕ} (hD : D ^ 4 ≤ K) (w : ℕ → ℂ) (x : ℕ → ZMod q)
    {R : ℝ} (hw : ∀ d ∈ Icc 1 D, ‖w d‖ ≤ R * Real.sqrt d)
    (d : ℕ) (hd : d ∈ Icc 1 D) (e : ℕ) (he : e ∈ Icc 1 D) :
    ‖∑ j ∈ Icc 1 K, (j : ℂ) * (twistTerm K w x j d * conj (twistTerm K w x j e))‖ ≤
      R ^ 2 * (22 * (K : ℝ) ^ 2 * jMass (d * e)) := by
  obtain ⟨hd0, hd'⟩ := mem_Icc.mp hd
  obtain ⟨he0, he'⟩ := mem_Icc.mp he
  have : NeZero d := ⟨by omega⟩
  have : NeZero e := ⟨by omega⟩
  let M := min (K / d) (K / e)
  let y := x d - x e
  let f (j : ℕ) := (j : ℂ) * ((jacobiSym j (d * e) : ℂ) * stdAddChar y ^ j)
  have hm : d * e * M ^ 2 ≤ K ^ 2 := by
    have h1 := (Nat.le_div_iff_mul_le hd0).mp (min_le_left (K / d) (K / e))
    have h2 := (Nat.le_div_iff_mul_le he0).mp (min_le_right (K / d) (K / e))
    calc _ = (M * d) * (M * e) := by ring
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul h1 h2
  have hk : (d * e) ^ 2 ≤ K := by
    refine le_trans ?_ hD
    rw [show D ^ 4 = (D * D) ^ 2 by ring]; gcongr
  have hj (j : ℕ) (_ : j ∈ Icc 1 K) : (j : ℂ) * (twistTerm K w x j d * conj (twistTerm K w x j e)) =
      if j ≤ M then (w d * conj (w e)) * f j else 0 := by
    simp only [twistTerm, M, le_min_iff, f, y, jacobiSym.mul_right, Int.cast_mul,
      sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_pow]
    split_ifs <;> first | omega | simp [map_mul]
    ring
  have hf : ((Icc 1 K).filter fun j => j ≤ M) = Icc 1 M := by
    have : M ≤ K := (min_le_left _ _).trans (Nat.div_le_self K d)
    ext; simp; omega
  rw [sum_congr rfl hj, ← sum_filter, hf, ← Finset.mul_sum, norm_mul, norm_mul, Complex.norm_conj]
  have hw' : ‖w d‖ * ‖w e‖ ≤ R ^ 2 * Real.sqrt (↑(d * e) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), sq, mul_mul_mul_comm]
    exact mul_le_mul (hw _ hd) (hw _ he) (norm_nonneg _) ((norm_nonneg _).trans (hw _ hd))
  refine (mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_jacobi y hm hk) (sq_nonneg _)

private lemma twist_second_moment {K D : ℕ} (hD : D ^ 4 ≤ K) (w : ℕ → ℂ) (x : ℕ → ZMod q)
    {R : ℝ} (hw : ∀ d ∈ Icc 1 D, ‖w d‖ ≤ R * Real.sqrt d) :
    (∑ j ∈ Icc 1 K, j * ‖∑ d ∈ Icc 1 D, twistTerm K w x j d‖ ^ 2 : ℝ) ≤
      R ^ 2 * (22 * (K : ℝ) ^ 2 * (1 + Real.log (D * D : ℕ)) ^ 20) := by
  let v := twistTerm K w x
  let u (d e : ℕ) := ∑ j ∈ Icc 1 K, (j : ℂ) * (v j d * conj (v j e))
  have he : (↑(∑ j ∈ Icc 1 K, j * ‖∑ d ∈ Icc 1 D, v j d‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, u d e := by
    simp only [u, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow,
      ← Complex.mul_conj', map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm (s := Icc 1 K) (t := Icc 1 D), sum_comm (s := Icc 1 D) (t := Icc 1 D)]
    exact sum_congr rfl fun _ _ => sum_comm
  have h (d : ℕ) (hd : d ∈ Icc 1 D) := norm_sum_le_of_le _ (cross_twist hD w x hw d hd)
  have h' := norm_sum_le_of_le _ h
  change ‖∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, u d e‖ ≤ _ at h'
  rw [← he, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h'
  simp_rw [← Finset.mul_sum] at h'
  exact h'.trans (by gcongr; exact jMass_pairs D)

private lemma twist_bound {K D : ℕ} (hD : D ^ 4 ≤ K) (w : ℕ → ℂ) (x : ℕ → ZMod q)
    {R : ℝ} (hr : 0 ≤ R) (hw : ∀ d ∈ Icc 1 D, ‖w d‖ ≤ R * Real.sqrt d)
    {L : ℝ} (hl : 1 ≤ L) (hk : 1 + Real.log K ≤ L) (hd : 1 + Real.log (D * D : ℕ) ≤ L) :
    ∑ j ∈ Icc 1 K, ‖∑ d ∈ Icc 1 D, twistTerm K w x j d‖ ≤ 5 * R * K * L ^ 11 := by
  let f (j : ℕ) := ‖∑ d ∈ Icc 1 D, twistTerm K w x j d‖
  have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 K) (fun i => (Real.sqrt i)⁻¹)
    (fun i => Real.sqrt i * f i)
  have he (i : ℕ) (hi : i ∈ Icc 1 K) : (Real.sqrt i)⁻¹ * (Real.sqrt i * f i) = f i := by
    have hp : 0 < i := (mem_Icc.mp hi).1
    rw [inv_mul_cancel_left₀ (by positivity)]
  rw [sum_congr rfl he] at hcs
  simp only [inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hcs
  have hs : (∑ i ∈ Icc 1 K, (i : ℝ)⁻¹) ≤ L := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      (harmonic_le_one_add_log K).trans hk
  have hz : 0 ≤ Real.log (D * D : ℕ) := by
    rcases Nat.eq_zero_or_pos D with h|h
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast Nat.mul_pos h h)
  apply le_of_sq_le_sq _ (by positivity)
  refine hcs.trans ((mul_le_mul hs (twist_second_moment hD w x hw) (by positivity)
    (by positivity)).trans ?_)
  calc _ ≤ L * (R ^ 2 * (22 * (K : ℝ) ^ 2 * L ^ 20)) := by gcongr
    _ = 22 * R ^ 2 * (K : ℝ) ^ 2 * L ^ 21 := by ring
    _ ≤ 25 * R ^ 2 * (K : ℝ) ^ 2 * L ^ 22 := by gcongr <;> norm_num
    _ = _ := by ring

private def mainLayer (r t : ℕ) (P : ℕ → Prop) (d : ℕ) : Prop :=
  d ∣ r / t ∧ t.Coprime (r / t / d) ∧ P (t * d)

private lemma layer_gcd {r t j d : ℕ} (ht : t ∣ r) (hj : j.Coprime (r / t))
    {P : ℕ → Prop} (hd : mainLayer r t P d) (ht0 : 0 < t) (hd0 : 0 < d) :
    (t * t * d * j).gcd r = t * d ∧ ((t * t * d * j) / (t * d)).gcd r = t := by
  have hr : t * d * (r / t / d) = r := by
    rw [mul_assoc, Nat.mul_div_cancel' hd.1, Nat.mul_div_cancel' ht]
  have hc : (t * j).Coprime (r / t / d) := Nat.coprime_mul_iff_left.mpr
    ⟨hd.2.1, hj.of_dvd_right (Nat.div_dvd_of_dvd hd.1)⟩
  rw [show t * t * d * j = t * d * (t * j) by ring, Nat.mul_div_cancel_left _ (Nat.mul_pos ht0 hd0)]
  constructor
  · calc _ = (t * d * (t * j)).gcd (t * d * (r / t / d)) := by rw [hr]
      _ = _ := by rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  · calc _ = (t * j).gcd (t * (r / t)) := by rw [Nat.mul_div_cancel' ht]
      _ = _ := by rw [Nat.gcd_mul_left, hj.gcd_eq_one, mul_one]

private lemma gsum_transfer {r t j d c : ℕ} [NeZero r] (hc : c.Coprime r)
    (ht : t ∣ r) (hj : j.Coprime (r / t)) {P : ℕ → Prop} (hd : mainLayer r t P d)
    (ht0 : 0 < t) (hd0 : 0 < d) :
    ‖gsum r (c * (t * t * d * j))‖ ≤ Real.sqrt (2 * (r : ℝ) * t) * Real.sqrt d ∧
      ∀ i : ℕ, i.Coprime (r / t) → i ≡ j [MOD 8] →
      (jacobiSym i (r / t) : ℂ) * jacobiSym i d * gsum r (c * (t * t * d * i)) =
      (jacobiSym j (r / t) : ℂ) * jacobiSym j d * gsum r (c * (t * t * d * j)) := by
  let m := r / t / d
  have he : m * (t * d) = r := by
    unfold m; rw [mul_comm, mul_assoc, Nat.mul_div_cancel' hd.1, Nat.mul_div_cancel' ht]
  have he' : d * m = r / t := Nat.mul_div_cancel' hd.1
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ he) (NeZero.pos r)
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero d := ⟨hd0.ne'⟩
  have : NeZero t := ⟨ht0.ne'⟩
  have hmp : m ∣ r / t := dvd_of_mul_left_eq _ he'
  have hc' := Nat.coprime_mul_iff_left.mpr ⟨hc.of_dvd_right (dvd_of_mul_right_eq _ he),
    (show t.Coprime m from hd.2.1)⟩
  have hg (i : ℕ) : gsum r (c * (t * t * d * i)) = (↑(t * d) : ℂ) * gsum m (c * t * i) := by
    have haux (n : ℕ) [NeZero n] (heq : m * (t * d) = n) :
        gsum n (c * (t * t * d * i)) = (↑(t * d) : ℂ) * gsum m (c * t * i) := by
      subst n
      rw [show c * (t * t * d * i) = (t * d) * (c * t * i) by ring, gsum_scale]
    exact haux r he
  have hu (i : ℕ) (hi : i.Coprime (r / t)) :
      (jacobiSym i (r / t) : ℂ) * jacobiSym i d = jacobiSym i m := by
    have hs : jacobiSym i d ^ 2 = 1 := jacobiSym.sq_one (by
      rw [Int.gcd_natCast_natCast]; exact hi.of_dvd_right hd.1)
    rw [← he', jacobiSym.mul_right, Int.cast_mul, mul_right_comm, ← sq, ← Int.cast_pow, hs,
      Int.cast_one, one_mul]
  constructor
  · rw [hg, norm_mul, Complex.norm_natCast]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h1 := gsum_norm (Nat.coprime_mul_iff_left.mpr ⟨hc', hj.of_dvd_right hmp⟩)
    apply (mul_le_mul_of_nonneg_left h1 (sq_nonneg (↑(t * d) : ℝ))).trans_eq
    rw [← he]; push_cast; ring
  · intro i hi hij
    rw [hu i hi, hu j hj, hg, hg, mul_left_comm, mul_left_comm (jacobiSym j m : ℂ),
      gsum_unit_rule m hc' (hi.of_dvd_right hmp) (hj.of_dvd_right hmp) hij]

private lemma layer_twist {r t c K D : ℕ} [NeZero r] (hc : c.Coprime r)
    (ht : t ∣ r) (ht0 : 0 < t) (x : ZMod q) (P : ℕ → Prop)
    [DecidablePred (mainLayer r t P)] (hD : D ^ 4 ≤ K) {L : ℝ} (hl : 1 ≤ L)
    (hk : 1 + Real.log K ≤ L) (hd : 1 + Real.log (D * D : ℕ) ≤ L) :
    ‖∑ j ∈ Icc 1 K with j.Coprime (r / t), ∑ d ∈ Icc 1 D with mainLayer r t P d ∧ j ≤ K / d,
      gsum r (c * (t * t * d * j)) * stdAddChar x ^ (t * t * d * j)‖ ≤
          40 * Real.sqrt (2 * (r : ℝ) * t) * K * L ^ 11 := by
  classical
  let S := (Icc 1 K).filter (fun j => j.Coprime (r / t))
  let f (j d : ℕ) := gsum r (c * (t * t * d * j)) * stdAddChar x ^ (t * t * d * j)
  let U (j : ℕ) := (Icc 1 D).filter fun d => mainLayer r t P d ∧ j ≤ K / d
  let R := Real.sqrt (2 * (r : ℝ) * t)
  have hbound (b : ℕ) (_ : b ∈ range 8) :
      ‖∑ j ∈ S with j % 8 = b, ∑ d ∈ U j, f j d‖ ≤ 5 * R * K * L ^ 11 := by
    let T := S.filter fun j => j % 8 = b
    rcases T.eq_empty_or_nonempty with h|h
    · change ‖∑ j ∈ T, _‖ ≤ _; rw [h, sum_empty, norm_zero]; unfold R; positivity
    obtain ⟨i, hi⟩ := h
    have hi' := (mem_filter.mp (mem_filter.mp hi).1).2
    let w (d : ℕ) := if mainLayer r t P d then
      (jacobiSym i (r / t) : ℂ) * jacobiSym i d * gsum r (c * (t * t * d * i)) else 0
    let y (d : ℕ) := (t * t * d) • x
    have hw (d : ℕ) (hd : d ∈ Icc 1 D) : ‖w d‖ ≤ R * Real.sqrt d := by
      unfold w
      split_ifs with h
      · rw [norm_mul, norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
          (gsum_transfer hc ht hi' h ht0 (mem_Icc.mp hd).1).1
        exact (mul_le_of_le_one_left (norm_nonneg _) (jacobi_norm _ _)).trans (jacobi_norm _ _)
      · rw [norm_zero]; unfold R; positivity
    have hj (j : ℕ) (hj : j ∈ T) : ‖∑ d ∈ U j, f j d‖ ≤
        ‖∑ d ∈ Icc 1 D, twistTerm K w y j d‖ := by
      have hj' := (mem_filter.mp (mem_filter.mp hj).1).2
      have hij : i ≡ j [MOD 8] := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have heq : (∑ d ∈ U j, f j d) =
          (jacobiSym j (r / t) : ℂ) * ∑ d ∈ Icc 1 D, twistTerm K w y j d := by
        unfold U; rw [Finset.mul_sum, sum_filter]
        refine sum_congr rfl fun d hdd => ?_
        unfold twistTerm w
        by_cases hvalid : mainLayer r t P d
        case neg => simp [hvalid]
        by_cases hsize : j ≤ K / d
        case neg => simp [hsize]
        rw [ite_eq_left (And.intro hvalid hsize), ite_eq_left hsize, ite_eq_left hvalid]
        have htrans := (gsum_transfer hc ht hj' hvalid ht0 (mem_Icc.mp hdd).1).2 i hi' hij
        have hsq : (jacobiSym j (r / t) : ℂ) ^ 2 = 1 := by
          exact_mod_cast (jacobiSym.sq_one (a := (j : ℤ)) (b := r / t)
            (by rw [Int.gcd_natCast_natCast]; exact hj'))
        have hsq' : (jacobiSym j d : ℂ) ^ 2 = 1 := by
          exact_mod_cast (jacobiSym.sq_one (a := (j : ℤ)) (b := d)
            (by rw [Int.gcd_natCast_natCast]; exact hj'.of_dvd_right hvalid.1))
        rw [htrans]
        unfold f y
        rw [AddChar.map_nsmul_eq_pow, pow_mul]
        linear_combination -((jacobiSym j d : ℂ) ^ 2 * gsum r (c * (t * t * d * j)) *
          (stdAddChar x ^ (t * t * d)) ^ j) * hsq -
          (gsum r (c * (t * t * d * j)) * (stdAddChar x ^ (t * t * d)) ^ j) * hsq'
      rw [heq, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (jacobi_norm _ _)
    exact (norm_sum_le_of_le T hj).trans ((sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ S).trans (filter_subset _ (Icc 1 K))) (fun _ _ _ => norm_nonneg _)).trans
        (twist_bound hD w y (Real.sqrt_nonneg _) hw hl hk hd))
  have h := norm_sum_le_of_le _ hbound
  rw [sum_fiberwise_of_maps_to (g := fun j => j % 8) (fun j (_ : j ∈ S) =>
    mem_range.mpr (Nat.mod_lt j (by decide : 0 < 8))), sum_const, card_range, nsmul_eq_mul] at h
  exact h.trans_eq (by unfold R; push_cast; ring)

private def layerTerms (r M G t : ℕ) (P : ℕ → Prop) [DecidablePred (mainLayer r t P)] :=
  ((Icc 1 (M / (t * t))).filter (fun j => j.Coprime (r / t))).sigma fun j =>
    (Icc 1 (G / t)).filter fun d => mainLayer r t P d ∧ j ≤ M / (t * t) / d

private lemma layer_terms_intro {r M G h : ℕ} (P : ℕ → Prop) [∀ t, DecidablePred (mainLayer r t P)]
    (hh : h ∈ Icc 1 M) (hG : h.gcd r ≤ G) (hP : P (h.gcd r)) :
    ∃ t ∈ (Icc 1 G).filter (fun i => i ∣ r), ∃ p ∈ layerTerms r M G t P, t * t * p.2 * p.1 = h := by
  let g := h.gcd r
  let m := h / g
  let t := m.gcd r
  let d := g / t
  let j := m / t
  have hh0 : 0 < h := (mem_Icc.mp hh).1
  have hg := Nat.gcd_pos_of_pos_left r hh0
  have hgh : g ∣ h := Nat.gcd_dvd_left _ _
  have hgr : g ∣ r := Nat.gcd_dvd_right _ _
  have hgm : g * m = h := Nat.mul_div_cancel' hgh
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hh0 hgh) hg
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hm
  have htr : t ∣ r := Nat.gcd_dvd_right _ _
  have htm : t ∣ m := Nat.gcd_dvd_left _ _
  have hmc : m.Coprime (r / g) := Nat.coprime_div_gcd_div_gcd hg
  have htc : t.Coprime (r / g) := hmc.of_dvd_left htm
  have htg : t ∣ g :=
    htc.dvd_of_dvd_mul_right (show t ∣ g * (r / g) by rwa [Nat.mul_div_cancel' hgr])
  have htd : t * d = g := Nat.mul_div_cancel' htg
  have htj : t * j = m := Nat.mul_div_cancel' htm
  have hj : j.Coprime (r / t) := Nat.coprime_div_gcd_div_gcd ht
  have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hg htg) ht
  have hj0 : 0 < j := Nat.div_pos (Nat.le_of_dvd hm htm) ht
  have hd : d ∣ r / t := by
    apply (Nat.mul_dvd_mul_iff_left ht).mp
    rwa [htd, Nat.mul_div_cancel' htr]
  have hvalid : mainLayer r t P d := by
    refine ⟨hd, ?_, htd.symm ▸ (show P g from hP)⟩
    rwa [Nat.div_div_eq_div_mul, htd]
  have he : t * t * d * j = h := by rw [show t * t * d * j = t * d * (t * j) by ring, htd, htj, hgm]
  have hle : j ≤ M / (t * t) / d := by
    rw [Nat.le_div_iff_mul_le hd0, Nat.le_div_iff_mul_le (Nat.mul_pos ht ht)]
    exact (show j * d * (t * t) = h by rw [← he]; ring).le.trans (mem_Icc.mp hh).2
  have hle' : d ≤ G / t := by
    rw [Nat.le_div_iff_mul_le ht, mul_comm, htd]; exact hG
  exact ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨ht, (Nat.le_of_dvd hg htg).trans hG⟩, htr⟩,
    ⟨j, d⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hj0, hle.trans (Nat.div_le_self _ _)⟩, hj⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, hle'⟩, hvalid, hle⟩⟩, he⟩

private lemma reindex_layers (r M G : ℕ) (P : ℕ → Prop) [DecidablePred P]
    [∀ t, DecidablePred (mainLayer r t P)] (f : ℕ → ℂ) :
    ∑ h ∈ Icc 1 M with h.gcd r ≤ G ∧ P (h.gcd r), f h =
      ∑ t ∈ Icc 1 G with t ∣ r, ∑ p ∈ layerTerms r M G t P, f (t * t * p.2 * p.1) := by
  let T := (Icc 1 G).filter fun t => t ∣ r
  let S := T.sigma fun t => layerTerms r M G t P
  let F (p : (_t : ℕ) × ((_j : ℕ) × ℕ)) := p.1 * p.1 * p.2.2 * p.2.1
  let U := (Icc 1 M).filter fun h => h.gcd r ≤ G ∧ P (h.gcd r)
  have hprops (p : (_t : ℕ) × ((_j : ℕ) × ℕ)) (hp : p ∈ S) :
      F p ∈ U ∧ (F p).gcd r = p.1 * p.2.2 ∧ ((F p) / ((F p).gcd r)).gcd r = p.1 := by
    obtain ⟨t, j, d⟩ := p
    obtain ⟨ht, hp⟩ := mem_sigma.mp hp
    obtain ⟨ht', htr⟩ := mem_filter.mp ht
    have ht0 : 0 < t := (mem_Icc.mp ht').1
    obtain ⟨hj, hd⟩ := mem_sigma.mp hp
    obtain ⟨hj', hjc⟩ := mem_filter.mp hj
    obtain ⟨hd', hv, hsize⟩ := mem_filter.mp hd
    obtain ⟨hd0, hdG⟩ := mem_Icc.mp hd'
    have hj0 := (mem_Icc.mp hj').1
    have he := layer_gcd htr hjc hv ht0 hd0
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ht0 ht0) hd0) hj0, by
      rw [Nat.le_div_iff_mul_le hd0, Nat.le_div_iff_mul_le (Nat.mul_pos ht0 ht0)] at hsize
      dsimp [F]; linarith only [hsize]⟩, by
        dsimp [F]; rw [he.1]
        exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ht0).mp hdG, hv.2.2⟩⟩,
        he.1, by dsimp [F]; rw [he.1]; exact he.2⟩
  have hi : Set.InjOn F (↑S) := by
    rintro ⟨t, j, d⟩ h ⟨t', j', d'⟩ h' he
    have a := hprops _ h
    have b := hprops _ h'
    rw [he] at a
    have ht : t = t' := a.2.2.symm.trans b.2.2
    subst t'
    have ht0 : 0 < t := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp h).1).1).1
    have hd : d = d' := Nat.eq_of_mul_eq_mul_left ht0 (a.2.1.symm.trans b.2.1)
    subst d'
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp (mem_sigma.mp h).2).2).1).1
    have hj : j = j' := Nat.eq_of_mul_eq_mul_left (show 0 < t * t * d by positivity) he
    rw [hj]
  have he : U = S.image F := by
    apply Subset.antisymm
    · intro h hh
      obtain ⟨hh', hg, hp⟩ := mem_filter.mp hh
      obtain ⟨t, ht, p, hp', he⟩ := layer_terms_intro P hh' hg hp
      exact mem_image.mpr ⟨⟨t, p⟩, mem_sigma.mpr ⟨ht, hp'⟩, he⟩
    · exact image_subset_iff.mpr fun p hp => (hprops _ hp).1
  change ∑ h ∈ U, f h = _
  rw [he, sum_image hi, sum_sigma]

private lemma gsum_small_gcd {r c M G : ℕ} [NeZero r] (hc : c.Coprime r)
    (hM : 1 ≤ M) (hg : G ^ 4 ≤ M) (x : ZMod q) (P : ℕ → Prop) [DecidablePred P] :
    ‖∑ h ∈ Icc 1 M with h.gcd r ≤ G ∧ P (h.gcd r), gsum r (c * h) * stdAddChar x ^ h‖ ≤
      40 * Real.sqrt (2 * (r : ℝ)) * M * (1 + Real.log M) ^ 12 := by
  classical
  let T := (Icc 1 G).filter (fun i => i ∣ r)
  let L := 1 + Real.log M
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hM))
  have hlog {u : ℕ} (hu : u ≤ M) : 1 + Real.log u ≤ L := by
    rcases Nat.eq_zero_or_pos u with h|h
    · simpa [h] using hl
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast hu))
  let B := 40 * Real.sqrt (2 * (r : ℝ)) * M * L ^ 11
  have hB : 0 ≤ B := by unfold B; positivity
  have hbound (t : ℕ) (ht : t ∈ T) :
      ‖∑ p ∈ layerTerms r M G t P, gsum r (c * (t * t * p.2 * p.1))
          * stdAddChar x ^ (t * t * p.2 * p.1)‖ ≤
      B * (t : ℝ)⁻¹ := by
    obtain ⟨ht', htr⟩ := mem_filter.mp ht
    have ht0 : 1 ≤ t := (mem_Icc.mp ht').1
    let D := G / t
    let K := M / (t * t)
    have hd : D ^ 4 ≤ K := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos ht0 ht0)).mpr
      calc D ^ 4 * (t * t) ≤ D ^ 4 * t ^ 4 := Nat.mul_le_mul_left _ (by
            rw [← sq]; exact Nat.pow_le_pow_right ht0 (by decide))
        _ = (D * t) ^ 4 := (mul_pow _ _ _).symm
        _ ≤ G ^ 4 := Nat.pow_le_pow_left (Nat.div_mul_le_self G t) _
        _ ≤ _ := hg
    have hd' : D * D ≤ M := by
      rw [← sq]
      rcases Nat.eq_zero_or_pos D with h|h
      · simp [h]
      exact (Nat.pow_le_pow_right h (by decide : 2 ≤ 4)).trans (hd.trans (Nat.div_le_self _ _))
    have hk := layer_twist hc htr ht0 x P hd hl (hlog (Nat.div_le_self _ _)) (hlog hd')
    unfold layerTerms; rw [sum_sigma]
    refine hk.trans ?_
    have hts : Real.sqrt t ≤ t := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      have : 1 ≤ (t : ℝ) := by exact_mod_cast ht0
      nlinarith
    have ht': (0 : ℝ) < t := by exact_mod_cast ht0
    have hK : (t : ℝ) * K ≤ M * (t : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ht']
      have h : (K : ℝ) * (t * t : ℝ) ≤ M := by exact_mod_cast Nat.div_mul_le_self M (t * t)
      linarith only [h]
    rw [Real.sqrt_mul (by positivity)]
    calc _ = 40 * Real.sqrt (2 * (r : ℝ)) * (Real.sqrt t * K) * L ^ 11 := by ring
      _ ≤ 40 * Real.sqrt (2 * (r : ℝ)) * (M * (t : ℝ)⁻¹) * L ^ 11 := by
        have := (mul_le_mul_of_nonneg_right hts (Nat.cast_nonneg K : (0 : ℝ) ≤ K)).trans hK
        gcongr
      _ = _ := by unfold B; ring
  have hG : G ≤ M := (Nat.le_self_pow (by decide) _).trans hg
  have ht : T ⊆ Icc 1 M := (filter_subset _ _).trans (Icc_subset_Icc le_rfl hG)
  have hsum : (∑ t ∈ T, (t : ℝ)⁻¹) ≤ L := by
    refine (sum_le_sum_of_subset_of_nonneg ht (by intros; positivity)).trans ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  rw [reindex_layers]
  have hb := norm_sum_le_of_le T hbound
  rw [← Finset.mul_sum] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum hB).trans_eq (by unfold B L; ring))

private lemma gsum_at_gcd {r c : ℕ} [NeZero r] (hc : c.Coprime r) (h : ℕ) :
    ‖gsum r (c * h)‖ ≤ Real.sqrt (2 * (r : ℝ)) * Real.sqrt (h.gcd r) := by
  let g := h.gcd r
  let m := r / g
  have hgr : g ∣ r := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos r)
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos r) hgr) hg
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero g := ⟨hg.ne'⟩
  have he : m * g = r := Nat.div_mul_cancel hgr
  have hc' : (c * (h / g)).Coprime m := Nat.coprime_mul_iff_left.mpr
    ⟨hc.of_dvd_right (Nat.div_dvd_of_dvd hgr), Nat.coprime_div_gcd_div_gcd hg⟩
  have heq (n : ℕ) [NeZero n] (hn : m * g = n) :
      gsum n (c * h) = g * gsum m (c * (h / g)) := by
    subst n
    rw [← gsum_scale, mul_left_comm, Nat.mul_div_cancel' (show g ∣ h from Nat.gcd_dvd_left _ _)]
  rw [heq _ he, norm_mul, Complex.norm_natCast]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (gsum_norm hc') (sq_nonneg (g : ℝ))).trans_eq ?_
  change _ = 2 * (r : ℝ) * g
  rw [← he, Nat.cast_mul]; ring

private lemma gsum_tail {r c M G : ℕ} [NeZero r] (hc : c.Coprime r)
    (x : ZMod q) (P : ℕ → Prop) [DecidablePred P] :
    Real.sqrt (G + 1 : ℝ) *
      ‖∑ h ∈ Icc 1 M with G < h.gcd r ∧ P (h.gcd r), gsum r (c * h) * stdAddChar x ^ h‖ ≤
        tau r * (M * Real.sqrt (2 * (r : ℝ))) := by
  let S := (Icc 1 M).filter fun h => G < h.gcd r ∧ P (h.gcd r)
  let f (h : ℕ) := gsum r (c * h) * stdAddChar x ^ h
  have hm (h : ℕ) (_ : h ∈ S) : h.gcd r ∈ r.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne _⟩
  have hb (g : ℕ) (hg : g ∈ r.divisors) :
      Real.sqrt (G + 1 : ℝ) * ‖∑ h ∈ S with h.gcd r = g, f h‖ ≤ M * Real.sqrt (2 * (r : ℝ)) := by
    let T := S.filter fun h => h.gcd r = g
    have h0 : 0 < g := Nat.pos_of_mem_divisors hg
    have ht (h : ℕ) (hh : h ∈ T) : g * (h / g) = h := by
      have he := (mem_filter.mp hh).2
      exact Nat.mul_div_cancel' (he ▸ Nat.gcd_dvd_left _ _)
    have hmap : Set.MapsTo (fun h => h / g) (↑T) (↑(Icc 1 (M / g))) := by
      intro h hh
      obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hh).1).1
      have h3 := ht _ hh
      exact mem_Icc.mpr ⟨by
        change 0 < h / g; by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h3; omega,
        Nat.div_le_div_right h2⟩
    have hi : Set.InjOn (fun h => h / g) (↑T) := by
      exact fun i hi j hj he => (ht i hi).symm.trans ((congrArg (g * ·) he).trans (ht j hj))
    have hc' : T.card ≤ M / g := by simpa using card_le_card_of_injOn _ hmap hi
    have hcg : (T.card : ℝ) * g ≤ M := by exact_mod_cast (Nat.le_div_iff_mul_le h0).mp hc'
    have hf (h : ℕ) (hh : h ∈ T) : Real.sqrt (G + 1 : ℝ) * ‖f h‖ ≤ g * Real.sqrt (2 * (r : ℝ)) := by
      have hgg := (mem_filter.mp hh).2
      have hg' := (mem_filter.mp (mem_filter.mp hh).1).2.1
      unfold f
      rw [norm_mul, norm_pow, norm_char, one_pow, mul_one]
      have h1 : (G : ℝ) + 1 ≤ h.gcd r := by exact_mod_cast hg'
      refine (mul_le_mul (Real.sqrt_le_sqrt h1) (gsum_at_gcd hc h)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [hgg, mul_left_comm, ← sq, Real.sq_sqrt (by positivity), mul_comm]
    have hh := sum_le_sum hf
    rw [← Finset.mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc] at hh
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans
      (hh.trans (mul_le_mul_of_nonneg_right hcg (by positivity)))
  have h := sum_le_sum hb
  rw [← Finset.mul_sum, sum_const, nsmul_eq_mul] at h
  change Real.sqrt (G + 1 : ℝ) * ‖∑ h ∈ S, f h‖ ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans h

private lemma tau_log_bound {n A k : ℕ} (hn : 0 < n) (ha : 1 ≤ A) (hk : n ≤ A ^ k) :
    (tau n : ℝ) ≤ 2 ^ k * (1 + Real.log A) ^ (2 ^ k : ℕ) * A := by
  obtain ⟨d, hd, _, ht⟩ := tau_small_divisor ha hn hk
  have h1 : 0 < d := (mem_Icc.mp hd).1
  have h2 : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast ha)
  have h3 := (single_le_sum (f := tauWeight k) (by unfold tauWeight; intros; positivity) hd).trans
    (tau_weight_bound k)
  have h4 : (tau n : ℝ) ≤ (2 * (tau d : ℝ)) ^ k := by exact_mod_cast ht
  have h5 : (d : ℝ) ≤ A := by exact_mod_cast (mem_Icc.mp hd).2
  calc _ ≤ _ := h4
    _ = 2 ^ k * tauWeight k d * d := by unfold tauWeight; rw [mul_pow]; field_simp
    _ ≤ _ := by gcongr

private lemma tau_cut {r M : ℕ} (hr : 0 < r) (hm : 1 ≤ M) (hb : r ≤ M ^ 5) :
    ∃ G : ℕ, G ^ 4 ≤ M ∧
      (tau r : ℝ) ≤ 2 ^ 51 * (1 + Real.log M) ^ (2 ^ 50 : ℕ) * Real.sqrt (G + 1 : ℝ) := by
  obtain ⟨A, hA, hAM, hA', hMA⟩ := min_root hm
  let G := Nat.findGreatest (fun i => i ^ 4 ≤ M) M
  have hg : G ^ 4 ≤ M := Nat.findGreatest_spec (P := fun i => i ^ 4 ≤ M) hm (by simpa using hm)
  have hg' : M < (G + 1) ^ 4 := by
    by_contra! he
    have hgm : G + 1 ≤ M := (Nat.le_self_pow (by decide) _).trans he
    exact Nat.lt_irrefl _ (Nat.le_findGreatest (P := fun i => i ^ 4 ≤ M) hgm he)
  have hle : A ≤ 2 * Real.sqrt (G + 1 : ℝ) := by
    have h : A ^ 10 ≤ 1024 * (G + 1) ^ 5 := hA'.trans (Nat.mul_le_mul_left _
      (hg'.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))))
    have he : (A : ℝ) ^ 10 ≤ 1024 * ((G : ℝ) + 1) ^ 5 := by exact_mod_cast h
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    rw [mul_pow, show (10 : ℕ) = 2 * 5 by rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
    norm_num; exact he
  have hl : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast hA)
  have hlog : Real.log A ≤ Real.log M := Real.log_le_log (by positivity) (by exact_mod_cast hAM)
  refine ⟨G, hg, (tau_log_bound hr hA (hb.trans hMA)).trans ?_⟩
  calc _ ≤ (2 : ℝ) ^ 50 * (1 + Real.log M) ^ (2 ^ 50 : ℕ) * (2 * Real.sqrt (G + 1 : ℝ)) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_right_comm ((2 : ℝ) ^ 50) _ 2, ← pow_succ]

private noncomputable def gaussBudget (N : ℕ) : ℝ :=
  (40 + 2 ^ 51 : ℝ) * (1 + Real.log N) ^ (2 ^ 50 : ℕ)

private lemma gsum_partial {r c M N : ℕ} [NeZero r] (hc : c.Coprime r)
    (hm : 1 ≤ M) (hb : r ≤ M ^ 5) (hmn : M ≤ N)
    (x : ZMod q) (P : ℕ → Prop) [DecidablePred P] :
    ‖∑ h ∈ Icc 1 M with P (h.gcd r), gsum r (c * h) * stdAddChar x ^ h‖ ≤
      gaussBudget N * Real.sqrt (2 * (r : ℝ)) * M := by
  obtain ⟨G, hg, hτ⟩ := tau_cut (NeZero.pos r) hm hb
  have hl : 1 ≤ 1 + Real.log M := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hm))
  have h' := gsum_tail (M := M) (G := G) hc x P
  let L := (1 + Real.log M) ^ (2 ^ 50 : ℕ)
  let R := Real.sqrt (2 * (r : ℝ))
  have htail : ‖∑ h ∈ Icc 1 M with G < h.gcd r ∧ P (h.gcd r), gsum r (c * h) * stdAddChar x ^ h‖ ≤
      2 ^ 51 * L * R * M := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt (G + 1 : ℝ) by positivity)
    refine (h'.trans (mul_le_mul_of_nonneg_right hτ (by positivity))).trans_eq ?_
    change 2 ^ 51 * L * _ * (M * R) = _
    have ha (a b c d e : ℝ) : a * b * c * (d * e) = c * (a * b * e * d) := by ring
    exact ha _ _ _ _ _
  have hhead := gsum_small_gcd hc hm hg x P
  have hL : (1 + Real.log M) ^ 12 ≤ L := pow_le_pow_right₀ hl (by decide : 12 ≤ 2 ^ 50)
  let S := (Icc 1 M).filter fun h => h.gcd r ≤ G ∧ P (h.gcd r)
  let T := (Icc 1 M).filter fun h => G < h.gcd r ∧ P (h.gcd r)
  have he : ((Icc 1 M).filter fun h => P (h.gcd r)) = S ∪ T := by
    ext i; simp only [S, T, mem_filter, mem_union]
    rcases le_or_gt (i.gcd r) G with h|h
    · simp [h, not_lt.mpr h]
    · simp [h, h.not_ge]
  have hd : Disjoint S T := by
    rw [disjoint_left]
    exact fun i hi hj => (mem_filter.mp hj).2.1.not_ge (mem_filter.mp hi).2.1
  have hL' : L ≤ (1 + Real.log N) ^ (2 ^ 50 : ℕ) := by
    unfold L; gcongr
  have hN : (40 + 2 ^ 51 : ℝ) * L ≤ gaussBudget N := mul_le_mul_of_nonneg_left hL' (by positivity)
  rw [he, sum_union hd]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hhead htail).trans ?_
  calc _ ≤ 40 * R * M * L + 2 ^ 51 * L * R * M := by gcongr
    _ = (40 + 2 ^ 51 : ℝ) * L * R * M := by
      have ha (a b c d e : ℝ) : a * c * d * b + e * b * c * d = (a + e) * b * c * d := by ring
      exact ha _ _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

private lemma gsum_complete_partial {r c M H N : ℕ} [NeZero r] (hc : c.Coprime r)
    (hH : 1 ≤ H) (hm : M ≤ 2 * H) (hr : r ≤ 2304 * H ^ 3) (hn : 2 * H ≤ N)
    (x : ZMod q) (P : ℕ → Prop) [DecidablePred P] :
    ‖∑ h ∈ Icc 1 M with P (h.gcd r), gsum r (c * h) * stdAddChar x ^ h‖ ≤
      (gaussBudget N + 48) * Real.sqrt (2 * (r : ℝ)) * (2 * H) := by
  have hN : 0 < N := by omega
  have hgb : 0 ≤ gaussBudget N := by
    unfold gaussBudget
    have := Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast hN)
    positivity
  by_cases hb : r ≤ M ^ 5
  · have hmp : 1 ≤ M := Nat.pos_of_ne_zero (by
      intro he; have := NeZero.pos r; simp [he] at hb; omega)
    refine (gsum_partial hc hmp hb (hm.trans hn) x P).trans ?_
    have : (M : ℝ) ≤ 2 * H := by exact_mod_cast hm
    gcongr; linarith
  let S := (Icc 1 M).filter fun h => P (h.gcd r)
  have hbound (h : ℕ) (hh : h ∈ S) :
      ‖gsum r (c * h) * stdAddChar x ^ h‖ ≤ Real.sqrt (2 * (r : ℝ)) * Real.sqrt M := by
    have hh' := mem_Icc.mp (mem_filter.mp hh).1
    rw [norm_mul, norm_pow, norm_char, one_pow, mul_one]
    apply (gsum_at_gcd hc h).trans
    have := (Nat.gcd_le_left r hh'.1).trans hh'.2
    gcongr
  have hu := norm_sum_le_of_le S hbound
  rw [sum_const, nsmul_eq_mul] at hu
  have hcard : S.card ≤ M := by
    simpa using card_le_card (filter_subset (fun h => P (h.gcd r)) (Icc 1 M))
  have h1 : M ^ 3 ≤ 2304 * H ^ 2 := by
    by_cases h : M ^ 2 ≤ H
    · calc M ^ 3 = M * M ^ 2 := by ring
        _ ≤ 2 * H * H := Nat.mul_le_mul hm h
        _ ≤ _ := by linarith only [Nat.zero_le (H ^ 2)]
    · apply (Nat.mul_le_mul_right_iff (by omega : 0 < H)).mp
      calc M ^ 3 * H ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ (by omega)
        _ = M ^ 5 := by ring
        _ ≤ r := by omega
        _ ≤ 2304 * H ^ 3 := hr
        _ = _ := by ring
  have h2 : (M : ℝ) * Real.sqrt M ≤ 48 * H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (M : ℝ) ^ 3 ≤ 2304 * (H : ℝ) ^ 2 := by exact_mod_cast h1
    linarith only [this]
  refine hu.trans ?_
  calc _ ≤ M * (Real.sqrt (2 * (r : ℝ)) * Real.sqrt M) := by gcongr
    _ = (M * Real.sqrt M) * Real.sqrt (2 * (r : ℝ)) := by ring
    _ ≤ (48 * H) * Real.sqrt (2 * (r : ℝ)) := by gcongr
    _ = 48 * Real.sqrt (2 * (r : ℝ)) * H := by ring
    _ ≤ _ := by gcongr <;> linarith

private lemma complete_miss {r H N : ℕ} [NeZero r] (hH : 2 ≤ H) (hr : r ≤ 2304 * H ^ 3)
    (hn : 2 * H ≤ N) {a b : ZMod r} (ha : IsUnit a) {s : ℕ}
    (hmiss : ∀ z : ℕ, s < z → z ≤ s + r → r < H * (a * (z : ZMod r) ^ 2 - b).valMinAbs.natAbs) :
    (r : ℝ) ≤ 288 * (gaussBudget N + 48) ^ 2 * H ^ 2 := by
  let t (z : ℕ) := a * (z : ZMod r) ^ 2 - b
  have he (h : ℕ) : (∑ z ∈ Ioc s (s + r), stdAddChar (t z) ^ h) =
      gsum r (a.val * h) * stdAddChar (-b) ^ h := by
    rw [show Ioc s (s + r) = Ico (s + 1) (s + r + 1) by ext; simp, sum_Ico_eq_sum_range,
      show s + r + 1 - (s + 1) = r by omega]
    let f (z : ZMod r) := stdAddChar ((↑(a.val * h) : ZMod r) * z ^ 2)
    have hsum : ∑ i ∈ range r, f (↑(s + 1 : ℕ) + i) = gsum r (a.val * h) := by
      rw [← sum_zmod_cast r (fun i => f (↑(s + 1 : ℕ) + i))]
      exact Equiv.sum_comp (Equiv.addLeft (↑(s + 1 : ℕ) : ZMod r)) f
    rw [← hsum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold f t
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      Nat.cast_mul, natCast_zmod_val, Nat.cast_add]
    congr 2; ring
  have hu (M : ℕ) (hm : M ≤ 2 * H) : ‖∑ h ∈ Icc 1 M, ∑ z ∈ Ioc s (s + r), stdAddChar (t z) ^ h‖ ≤
      (gaussBudget N + 48) * Real.sqrt (2 * (r : ℝ)) * (2 * H) := by
    simp_rw [he]
    have hc := (isUnit_iff_coprime a.val r).mp (by rwa [natCast_zmod_val])
    simpa only [filter_true] using gsum_complete_partial hc (by omega : 1 ≤ H) hm hr hn (-b)
      (fun _ => True)
  have h := signed_bias_of_miss (by omega : 0 < H) (S := Ioc s (s + r)) (t := t)
    (fun z hz => hmiss z (mem_Ioc.mp hz).1 (mem_Ioc.mp hz).2) hu
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r by exact_mod_cast NeZero.pos r)
  linarith only [hsq]

private lemma complete_budget_aux (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      288 * (A * (1 + Real.log N) ^ k + 48) ^ 2 < Real.log N ^ C := by
  let B := A * 2 ^ k + 48
  have hB : 0 < B := by unfold B; positivity
  have hlog : ∀ᶠ N : ℕ in atTop, 288 * B ^ 2 + 2 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨(↑(k * 2 + 1 : ℕ) : ℝ), by positivity, ?_⟩
  filter_upwards [hlog] with N hl
  have hL : 1 ≤ Real.log N := by linarith [sq_nonneg B]
  have h0 : 0 < Real.log N := by linarith
  have hu : A * (1 + Real.log N) ^ k + 48 ≤ B * Real.log N ^ k := by
    unfold B
    rw [add_mul, mul_assoc, ← mul_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by positivity)) (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL))
  rw [Real.rpow_natCast, pow_succ' _ (k * 2), pow_mul _ k 2]
  calc _ ≤ 288 * (B * Real.log N ^ k) ^ 2 := by gcongr
    _ = 288 * B ^ 2 * (Real.log N ^ k) ^ 2 := by rw [mul_pow, mul_assoc]
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)

private lemma complete_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      288 * (gaussBudget N + 48) ^ 2 < Real.log N ^ C :=
  complete_budget_aux _ _ (by positivity)

end Discrepancy

section MajorArcs

open ZMod
open scoped ComplexConjugate

variable {Q : ℕ} [NeZero Q]

private lemma primitive_near {M X A r : ℕ} {a : ZMod Q} (ha : nearDen X M A (2 * a) r) :
    ∃ R c : ℕ, nearDen X M (2 * A) a R ∧ c.Coprime R ∧
      (a.val : ℤ) * R = (Q : ℤ) * c + (a * (R : ZMod Q)).valMinAbs := by
  let S := 2 * r
  let z := (a * (S : ZMod Q)).valMinAbs
  have hs : 0 < S := Nat.mul_pos (by decide) ha.1
  have hq := NeZero.pos Q
  have he : (2 * a) * (r : ZMod Q) = a * (S : ZMod Q) := by unfold S; push_cast; ring
  have hz : M * X * z.natAbs ≤ A * Q := by unfold z; rw [← he]; exact ha.2.2
  have hd : (Q : ℤ) ∣ (a.val : ℤ) * S - z := by
    rw [← intCast_zmod_eq_zero_iff_dvd]
    simp [z]
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 ≤ k := by
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg Q)
    have h2 : z.natAbs ≤ Q / 2 := natAbs_valMinAbs_le _
    have h3 : (0 : ℤ) ≤ (a.val : ℤ) * S := by positivity
    omega
  let d := Nat.gcd k.toNat S
  let c := k.toNat / d
  let R := S / d
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hs
  have hdS : d ∣ S := Nat.gcd_dvd_right _ _
  have heS : d * R = S := Nat.mul_div_cancel' hdS
  have hec : (d : ℤ) * c = k := by
    rw [← Nat.cast_mul, show d * c = k.toNat from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Int.toNat_of_nonneg hk0]
  let t := (a.val : ℤ) * R - (Q : ℤ) * c
  have het : (d : ℤ) * t = z := by
    unfold t
    have hS : (d : ℤ) * R = S := by exact_mod_cast heS
    linear_combination hk + (a.val : ℤ) * hS - (Q : ℤ) * hec
  have ht : t.natAbs ≤ z.natAbs := by
    rw [← het, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ hd0
  have hval : (a * (R : ZMod Q)).valMinAbs = t := by
    apply (valMinAbs_spec _ _).mpr
    have hz' := (a * (S : ZMod Q)).valMinAbs_mem_Ioc
    change -(Q : ℤ) < z * 2 ∧ z * 2 ≤ Q at hz'
    refine ⟨by simp [t], ?_, ?_⟩
    · have h : -(Q : ℤ) < (d : ℤ) * t * 2 := by rw [het]; exact hz'.1
      by_contra! hh
      have h' := mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg d)
      have h'' := Nat.le_mul_of_pos_left Q hd0
      have : (Q : ℤ) ≤ d * (Q : ℤ) := by exact_mod_cast h''
      linarith
    · have h := (a * (S : ZMod Q)).natAbs_valMinAbs_le
      change z.natAbs ≤ Q / 2 at h; omega
  refine ⟨R, c, ⟨Nat.div_pos (Nat.le_of_dvd hs hdS) hd0, ?_, ?_⟩,
    Nat.coprime_div_gcd_div_gcd hd0, ?_⟩
  · apply (Nat.div_le_self S d).trans
    unfold S; rw [mul_assoc]; exact Nat.mul_le_mul_left _ ha.2.1
  · rw [hval]
    exact (Nat.mul_le_mul_left _ ht).trans (hz.trans (by rw [mul_assoc]; omega))
  · rw [hval]; unfold t; ring

private lemma align_near {X M A R : ℕ} (h0 : 0 < X) (hM : 8 * A ^ 2 < M)
    {a : ZMod Q} (hr : nearDen X M (2 * A) a R) {n : ℕ}
    (hn : nearDen X M A (2 * a) n) :
    (R : ℤ) * (2 * a * (n : ZMod Q)).valMinAbs = 2 * n * (a * (R : ZMod Q)).valMinAbs := by
  let z := (2 * a * (n : ZMod Q)).valMinAbs
  let t := (a * (R : ZMod Q)).valMinAbs
  let y := (R : ℤ) * z - 2 * n * t
  have hq := NeZero.pos Q
  have hd : (Q : ℤ) ∣ y := by
    rw [← intCast_zmod_eq_zero_iff_dvd]
    simp only [y, z, t, Int.cast_sub, Int.cast_mul, coe_valMinAbs, Int.cast_ofNat, Int.cast_natCast]
    ring
  have h1 : M * X * (R * z.natAbs) ≤ 2 * A ^ 2 * X * Q := by
    have h := Nat.mul_le_mul hr.2.1 hn.2.2
    unfold z; linarith only [h]
  have h2 : M * X * (2 * n * t.natAbs) ≤ 4 * A ^ 2 * X * Q := by
    have h := Nat.mul_le_mul hn.2.1 hr.2.2
    unfold t; linarith only [h]
  have h3 : M * X * y.natAbs < M * X * Q := by
    have h := Int.natAbs_sub_le ((R : ℤ) * z) (2 * n * t)
    simp only [Int.natAbs_mul, Int.natAbs_natCast, show Int.natAbs 2 = 2 by decide] at h
    unfold y
    linarith only [h1, h2, Nat.mul_le_mul_left (M * X) h,
      Nat.mul_lt_mul_of_pos_right hM (Nat.mul_pos h0 hq), Nat.zero_le (A ^ 2 * X * Q)]
  have hlt := (Nat.mul_lt_mul_left (Nat.mul_pos (by omega : 0 < M) h0)).mp h3
  apply sub_eq_zero.mp
  exact Int.eq_zero_of_abs_lt_dvd hd (by rw [Int.abs_eq_natAbs]; exact_mod_cast hlt)

private lemma line_factor {R c n : ℕ} {a : ZMod Q} (hc : c.Coprime R)
    (he : (a.val : ℤ) * R = (Q : ℤ) * c + (a * (R : ZMod Q)).valMinAbs)
    (hl : (R : ℤ) * (2 * a * (n : ZMod Q)).valMinAbs = 2 * n * (a * (R : ZMod Q)).valMinAbs) :
    R ∣ 2 * n := by
  have hd : (Q : ℤ) ∣ 2 * (a.val : ℤ) * n - (2 * a * (n : ZMod Q)).valMinAbs := by
    rw [← intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k, hk⟩ := hd
  apply hc.symm.dvd_of_dvd_mul_left
  apply Int.natCast_dvd_natCast.mp
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ (show (Q : ℤ) ≠ 0 by exact_mod_cast NeZero.ne Q)
  push_cast
  linear_combination R * hk - (2 * (n : ℤ)) * he + hl

private def aligned (a : ZMod Q) (R i : ℕ) : Prop :=
  (R : ℤ) * (2 * a * (i : ZMod Q)).valMinAbs = 2 * i * (a * (R : ZMod Q)).valMinAbs

private def scaleD (X M : ℕ) (a : ZMod Q) (R : ℕ) :=
  R * Q + M * X ^ 2 * (a * (R : ZMod Q)).valMinAbs.natAbs

private lemma aligned_bound {R c X M h B : ℕ} {a : ZMod Q} (hr : 0 < R) (hc : c.Coprime R)
    (he : (a.val : ℤ) * R = (Q : ℤ) * c + (a * (R : ZMod Q)).valMinAbs)
    (hh : 1 ≤ h) (hh' : h ≤ M) (hrg : h.gcd R * X * Q ≤ B * scaleD X M a R)
    {S : Finset ℕ} (hs : S ⊆ shortSteps X (2 * a * (h : ZMod Q)))
      (hl : ∀ j ∈ S, aligned a R (h * j)) :
    h * S.card ≤ 3 * B * M := by
  let g := h.gcd R
  let D := scaleD X M a R
  let t := (a * (R : ZMod Q)).valMinAbs.natAbs
  have hq := NeZero.pos Q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hr
  have hD : 0 < D := by unfold D scaleD; positivity
  let f (j : ℕ) := 2 * j * g / R
  have hf (j : ℕ) (hj : j ∈ S) : f j * R = 2 * j * g := by
    have hd := line_factor hc he (hl j hj)
    have hd' : R ∣ 2 * j * h := by rwa [show 2 * j * h = 2 * (h * j) by ring]
    have h1 : R ∣ 2 * j * R := dvd_mul_left _ _
    apply Nat.div_mul_cancel
    rw [show 2 * j * g = (2 * j * h).gcd (2 * j * R) from (Nat.gcd_mul_left _ _ _).symm]
    exact Nat.dvd_gcd hd' h1
  have hmap : Set.MapsTo f (↑S) (↑(Icc 1 (3 * B * M / h))) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_filter.mp (hs hj)
    obtain ⟨hj0, hjx⟩ := mem_Icc.mp hj1
    have hf' := hf j hj
    have hfj : 0 < f j := Nat.pos_of_ne_zero (fun hz => by
      have hpos : 0 < 2 * j * g := by positivity
      rw [hz, zero_mul] at hf'; omega)
    refine mem_Icc.mpr ⟨hfj, (Nat.le_div_iff_mul_le hh).mpr ?_⟩
    have ht : R * (2 * a * (h : ZMod Q) * (j : ZMod Q)).valMinAbs.natAbs = 2 * (h * j) * t := by
      have hl' := congrArg Int.natAbs (hl j hj)
      simp only [Int.natAbs_mul, Int.natAbs_natCast, show Int.natAbs 2 = 2 by decide,
        Nat.cast_mul, ← mul_assoc] at hl'
      simpa only [t, mul_assoc] using hl'
    have hjz : f j * h * t = g * (2 * a * (h : ZMod Q) * (j : ZMod Q)).valMinAbs.natAbs := by
      apply Nat.eq_of_mul_eq_mul_left hr
      linear_combination (h * t) * hf' - g * ht
    have h1 : f j * h * (R * Q) ≤ 2 * M * (g * X * Q) := by
      linarith only [congrArg (fun y => y * h * Q) hf',
        Nat.mul_le_mul_right (2 * g * Q) (Nat.mul_le_mul hh' hjx)]
    have h2 : f j * h * (M * X ^ 2 * t) ≤ M * (g * X * Q) := by
      linarith only [congrArg (fun y => y * M * X ^ 2) hjz, Nat.mul_le_mul_left (M * g * X) hj2]
    apply (Nat.mul_le_mul_right_iff hD).mp
    change f j * h * (R * Q + M * X ^ 2 * t) ≤ 3 * B * M * D
    change g * X * Q ≤ B * D at hrg
    linarith only [h1, h2, Nat.mul_le_mul_left (3 * M) hrg]
  have hinj : Set.InjOn f (↑S) := by
    intro i hi j hj he
    have heq : 2 * i * g = 2 * j * g := (hf i hi).symm.trans ((congrArg (· * R) he).trans (hf j hj))
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.eq_of_mul_eq_mul_right hg heq)
  have hb : S.card ≤ 3 * B * M / h := by simpa using card_le_card_of_injOn f hmap hinj
  rw [mul_comm]; exact (Nat.le_div_iff_mul_le hh).mp hb

private lemma off_D {R X M A : ℕ} {a : ZMod Q} (hx : 0 < X) (hm : 8 * A ^ 2 < M)
    (hr : nearDen X M (2 * A) a R) {i : ℕ} (hi : ¬aligned a R i) :
    ∀ n, nearDen X M A (2 * a) n → ¬onLine (2 * a) n i := by
  intro n hn hline
  have h1 := align_near hx hm hr hn
  unfold onLine at hline
  apply hi
  unfold aligned
  apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn.1.ne')
  linear_combination (R : ℤ) * hline + (i : ℤ) * h1

private lemma off_count {M X A R k : ℕ} (a : ZMod Q) (hX : 0 < X) (hm : 8 * A ^ 2 < M)
    (ha : 1 ≤ A) (haM : A ≤ M) (hk : M ^ 5 ≤ A ^ k) (hr : nearDen X M (2 * A) a R)
    {U : Finset ℕ} (hu : U ⊆ Icc 1 M) (T : ℕ → Finset ℕ)
    (ht : ∀ h ∈ U, T h ⊆ shortSteps X (2 * a * (h : ZMod Q)))
    (hoff : ∀ h ∈ U, ∀ j ∈ T h, ¬aligned a R (h * j)) :
    ∑ h ∈ U, ((T h).card : ℝ) ≤
      2 ^ k * (36 * (M : ℝ)) * (1 + Real.log A) ^ (2 ^ k : ℕ) + 36 * Real.sqrt X := by
  classical
  let S := (boxHits X M (2 * a)).filter fun i => ¬aligned a R i
  let f (n : ℕ) := (U.filter fun h => h ∣ n).card
  have hf (h : ℕ) (hh : h ∈ U) : (T h).card ≤ ∑ n ∈ S, if h ∣ n then 1 else (0 : ℕ) := by
    have hh' := mem_Icc.mp (hu hh)
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    refine card_le_card_of_injOn (fun j => h * j) ?_
      (fun i _ j _ he => Nat.eq_of_mul_eq_mul_left hh'.1 he)
    intro j hj
    obtain ⟨hj', hb⟩ := mem_filter.mp (ht h hh hj)
    have hj'' := mem_Icc.mp hj'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hh'.1 hj''.1, Nat.mul_le_mul hh'.2 hj''.2⟩, ?_⟩, hoff h hh j hj⟩,
        dvd_mul_right _ _⟩
    change X * (2 * a * (↑(h * j) : ZMod Q)).valMinAbs.natAbs ≤ Q
    rwa [Nat.cast_mul, ← mul_assoc]
  have hsum : ∑ h ∈ U, ((T h).card : ℝ) ≤ ∑ n ∈ S, (f n : ℝ) := by
    have hh := sum_le_sum hf
    rw [sum_comm] at hh
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one] at hh
    unfold f; exact_mod_cast hh
  have hs : S ⊆ boxHits X M (2 * a) := filter_subset _ _
  have hv : ∀ i ∈ S, ∀ r, nearDen X M A (2 * a) r → ¬onLine (2 * a) r i :=
    fun i hi => off_D hX hm hr (mem_filter.mp hi).2
  refine hsum.trans ?_
  by_cases h : X ≤ M ^ 4
  · have h1 : M * X ≤ A ^ k :=
    (Nat.mul_le_mul_left M h).trans ((show M * M ^ 4 = M ^ 5 by ring).le.trans hk)
    refine le_add_of_le_of_nonneg (le_trans ?_ (short_tau hX ha haM h1 hs hv)) (by positivity)
    apply sum_le_sum; intro n hn
    have hn0 : 0 < n := (mem_Icc.mp (mem_filter.mp (hs hn)).1).1
    exact Nat.cast_le.mpr (card_le_card fun d hd => Nat.mem_divisors.mpr
      ⟨(mem_filter.mp hd).2, hn0.ne'⟩)
  · have hh : (M : ℝ) ^ 2 ≤ Real.sqrt X := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]; exact_mod_cast (le_of_lt (lt_of_not_ge h))
    have hla : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast ha)
    have hM : 1 ≤ M := ha.trans haM
    have hS : S.card ≤ 36 * M := by
      simpa using short_divisible hX hs hv (d := 1) le_rfl ha hM
    have h' (n : ℕ) (_ : n ∈ S) : (f n : ℝ) ≤ M := by
      exact_mod_cast (show f n ≤ M by
        simpa using card_le_card ((filter_subset (fun h => h ∣ n) U).trans hu))
    refine le_add_of_nonneg_of_le (by positivity) ((sum_le_sum h').trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have h1 : (S.card : ℝ) ≤ 36 * M := by exact_mod_cast hS
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M : (0 : ℝ) ≤ M), hh]

private lemma regular_steps {M X A R k B c : ℕ} (a : ZMod Q) (hX : 0 < X) (hm : 8 * A ^ 2 < M)
    (ha : 1 ≤ A) (haM : A ≤ M) (hk : M ^ 5 ≤ A ^ k) (hr : nearDen X M (2 * A) a R)
    (hc : c.Coprime R) (he : (a.val : ℤ) * R = (Q : ℤ) * c + (a * (R : ZMod Q)).valMinAbs)
    {U : Finset ℕ} (hu : U ⊆ Icc 1 M) (hreg : ∀ h ∈ U, h.gcd R * X * Q ≤ B * scaleD X M a R) :
    ∑ h ∈ U, ((shortSteps X (2 * a * (h : ZMod Q))).card : ℝ) ≤
      2 ^ k * (36 * (M : ℝ)) * (1 + Real.log A) ^ (2 ^ k : ℕ) + 36 * Real.sqrt X +
        3 * B * M * (1 + Real.log M) := by
  classical
  let S (h : ℕ) := shortSteps X (2 * a * (h : ZMod Q))
  let T (h : ℕ) := (S h).filter fun j => ¬aligned a R (h * j)
  let V (h : ℕ) := (S h).filter fun j => aligned a R (h * j)
  have ht := off_count a hX hm ha haM hk hr hu T (fun _ _ => filter_subset _ _)
    (fun _ _ _ hj => (mem_filter.mp hj).2)
  have hv (h : ℕ) (hh : h ∈ U) : ((V h).card : ℝ) ≤ 3 * B * M * (h : ℝ)⁻¹ := by
    have hh' := mem_Icc.mp (hu hh)
    have h1 := aligned_bound hr.1 hc he hh'.1 hh'.2 (hreg h hh) (S := V h)
      (filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2)
    rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hh'.1 : (0 : ℝ) < h), mul_comm]
    exact_mod_cast h1
  have hsum : (∑ h ∈ U, (h : ℝ)⁻¹) ≤ 1 + Real.log M := by
    refine (sum_le_sum_of_subset_of_nonneg hu (by intros; positivity)).trans ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  have hv' := sum_le_sum hv
  rw [← Finset.mul_sum] at hv'
  refine le_trans ?_ (add_le_add ht (hv'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))))
  rw [← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  change ((S h).card : ℝ) ≤ _
  unfold T V; rw [add_comm, ← Nat.cast_add, card_filter_add_card_filter_not]

private noncomputable def qWave (a b : ZMod Q) (s X h : ℕ) :=
  ∑ z ∈ Ioc s (s + X), stdAddChar (a * (z : ZMod Q) ^ 2 - b) ^ h

private lemma qWave_weyl (a b : ZMod Q) (s X h : ℕ) :
    ‖qWave a b s X h‖ ^ 2 ≤ 4 * ((shortSteps X (2 * a * (h : ZMod Q))).card + 1 : ℝ) *
      X * (1 + Real.log X) := by
  have h1 := quadratic_weyl s X ((h : ZMod Q) * a)
  rw [show 2 * ((h : ZMod Q) * a) = 2 * a * h by ring] at h1
  unfold qWave
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_pow, ← Finset.sum_mul,
    norm_mul, norm_pow, norm_char, one_pow, mul_one]
  simp_rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc]
  exact h1

private lemma reg_wave_aux {X M : ℕ} (a b : ZMod Q) (s : ℕ) {U : Finset ℕ}
    (hu : U ⊆ Icc 1 M) :
    ‖∑ h ∈ U, qWave a b s X h‖ ^ 2 ≤
      M * (4 * ((∑ h ∈ U, ((shortSteps X (2 * a * (h : ZMod Q))).card : ℝ)) + M) * X *
        (1 + Real.log X)) := by
  have h1 := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun h => ‖qWave a b s X h‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 := sum_le_sum fun h (_ : h ∈ U) => qWave_weyl a b s X h
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_add_distrib, sum_const,
    nsmul_eq_mul, mul_one] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (h1.trans ?_)
  have hc : U.card ≤ M := by simpa using card_le_card hu
  have hl : 0 ≤ Real.log X := by
    rcases Nat.eq_zero_or_pos X with h|h
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast h)
  exact mul_le_mul (by exact_mod_cast hc) (h2.trans (by gcongr)) (by positivity) (by positivity)

private lemma regular_wave {X M A R c B k : ℕ} {a : ZMod Q} (s : ℕ) (b : ZMod Q)
    (hX : 0 < X) (hm : 8 * A ^ 2 < M) (ha : 1 ≤ A) (haM : A ≤ M) (hk : M ^ 5 ≤ A ^ k)
    (hr : nearDen X M (2 * A) a R) (hc : c.Coprime R)
    (he : (a.val : ℤ) * R = (Q : ℤ) * c + (a * (R : ZMod Q)).valMinAbs)
    {U : Finset ℕ} (hu : U ⊆ Icc 1 M) (hreg : ∀ h ∈ U, h.gcd R * X * Q ≤ B * scaleD X M a R)
    {L : ℝ} (hl : 100000 ≤ L) (hbl : B ≤ L) (hml : 1 + Real.log M ≤ L)
    (hxl : 1 + Real.log X ≤ L) (hal : (2 : ℝ) ^ k * (1 + Real.log A) ^ (2 ^ k : ℕ) ≤ L)
    (hlx : L ^ 6 * M ≤ Real.sqrt X) :
    ‖∑ h ∈ U, qWave a b s X h‖ ≤ X / (16 : ℝ) := by
  have hl1 : 1 ≤ L := by linarith
  have hle : (M : ℝ) ≤ Real.sqrt X := (le_mul_of_one_le_left (Nat.cast_nonneg M)
    (one_le_pow₀ hl1)).trans hlx
  have ht := regular_steps a hX hm ha haM hk hr hc he hu hreg
  have hbound : (∑ h ∈ U, ((shortSteps X (2 * a * (h : ZMod Q))).card : ℝ)) + M ≤
      76 * Real.sqrt X * L ^ 2 := by
    have hla : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast ha)
    have hlm : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (ha.trans haM))
    have h1 : 2 ^ k * (36 * (M : ℝ)) * (1 + Real.log A) ^ (2 ^ k : ℕ) ≤
        36 * Real.sqrt X * L ^ 2 := by
      rw [mul_comm ((2 : ℝ) ^ k), mul_assoc]
      have := hal.trans (by nlinarith : L ≤ L ^ 2)
      gcongr
    have h2 : (3 : ℝ) * B * M * (1 + Real.log M) ≤ 3 * L * Real.sqrt X * L := by gcongr
    have h3 : Real.sqrt X ≤ Real.sqrt X * L ^ 2 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hl1)
    linarith only [ht, h1, h2, h3, hle]
  have hmx : 77824 * L ^ 3 * M ≤ Real.sqrt X := by
    refine le_trans ?_ hlx
    rw [show L ^ 6 = L ^ 3 * L ^ 3 by ring]
    have h3 : 77824 ≤ L ^ 3 :=
      (show (77824 : ℝ) ≤ L by linarith).trans (le_self_pow₀ hl1 (by decide))
    gcongr
  have hx : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  apply le_of_sq_le_sq _ (by positivity)
  refine (reg_wave_aux a b s hu).trans ?_
  calc _ ≤ M * (4 * (76 * Real.sqrt X * L ^ 2) * X * L) := by gcongr
    _ = (77824 * L ^ 3 * M) * (Real.sqrt X * X / 256) := by ring
    _ ≤ Real.sqrt X * (Real.sqrt X * X / 256) := by gcongr
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]; ring

private lemma norm_pow_sub_one {x : ℂ} (hx : ‖x‖ = 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ n * ‖x - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp [hx]

private lemma shift_parts (f g : ℕ → ℂ) (s X : ℕ) :
    ∑ z ∈ Ioc s (s + X), g z * (f (z + 1) - f z) =
      g (s + X + 1) * f (s + X + 1) - g (s + 1) * f (s + 1) +
        ∑ z ∈ Ioc s (s + X), (g z - g (z + 1)) * f (z + 1) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [← Nat.add_assoc, sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega), ih]
    ring

private lemma phase_first {s X : ℕ} {f v : ℕ → ℂ} {E : ℝ} (he : 0 < E)
    (hf : ∀ n, ‖f n‖ = 1) (hv : ∀ n, f (n + 1) - f n = v n * f n)
    (hl : ∀ n, s < n → n ≤ s + X + 1 → E ≤ ‖v n‖)
    (hd : ∀ n, X * ‖v (n + 1) - v n‖ ≤ 2 * E) :
    E * ‖∑ n ∈ Ioc s (s + X), f n‖ ≤ 4 := by
  let g (n : ℕ) := (v n)⁻¹
  have h0 (n : ℕ) (hn : s < n) (hn' : n ≤ s + X + 1) : v n ≠ 0 :=
    norm_pos_iff.mp (he.trans_le (hl n hn hn'))
  have hg (n : ℕ) (hn : s < n) (hn' : n ≤ s + X + 1) : E * ‖g n * f n‖ ≤ 1 := by
    rw [norm_mul, hf, mul_one, norm_inv, ← div_eq_mul_inv]
    exact (div_le_one (he.trans_le (hl n hn hn'))).mpr (hl n hn hn')
  have heq (n : ℕ) (hn : n ∈ Ioc s (s + X)) : f n = g n * (f (n + 1) - f n) := by
    rw [mem_Ioc] at hn
    unfold g; rw [hv, inv_mul_cancel_left₀ (h0 _ hn.1 (by omega))]
  have hd' (n : ℕ) (hn : n ∈ Ioc s (s + X)) :
      X * (E * ‖(g n - g (n + 1)) * f (n + 1)‖) ≤ 2 := by
    rw [mem_Ioc] at hn
    have h1 := hl _ hn.1 (by omega)
    have h2 := hl (n + 1) (by omega) (by omega)
    unfold g
    rw [norm_mul, hf, mul_one, inv_sub_inv (h0 _ hn.1 (by omega)) (h0 _ (by omega) (by omega)),
      norm_div, norm_mul, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by
        exact mul_pos (he.trans_le h1) (he.trans_le h2))]
    linarith only [mul_le_mul_of_nonneg_left (hd n) he.le,
      mul_le_mul h1 h2 he.le (he.trans_le h1).le]
  have hu : E * ‖∑ n ∈ Ioc s (s + X), (g n - g (n + 1)) * f (n + 1)‖ ≤ 2 := by
    rcases Nat.eq_zero_or_pos X with hx|hx
    · simp [hx]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < X by exact_mod_cast hx)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) he.le)
      (Nat.cast_nonneg X)) ?_
    have h := sum_le_sum hd'
    rwa [← Finset.mul_sum, ← Finset.mul_sum, sum_const, Nat.card_Ioc,
      Nat.add_sub_cancel_left, nsmul_eq_mul] at h
  rw [sum_congr rfl heq, shift_parts]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) he.le).trans ?_
  rw [mul_add]
  have h :=
    mul_le_mul_of_nonneg_left (norm_sub_le (g (s + X + 1) * f (s + X + 1))
      (g (s + 1) * f (s + 1))) he.le
  linarith only [h, hu, hg (s + X + 1) (by omega) le_rfl, hg (s + 1) (by omega) (by omega)]

private lemma phase_sum_bound (s X : ℕ) {w u : ℂ} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (hlt : (2 * (2 * (s + X + 1) + 1) : ℝ) * ‖u - 1‖ ≤ ‖w - 1‖) :
    ‖w - 1‖ * ‖∑ z ∈ Ioc s (s + X), w ^ z * u ^ (z ^ 2)‖ ≤ 8 := by
  rcases eq_or_ne w 1 with he|he
  · simp [he]
  let v (n : ℕ) := w * u ^ (2 * n + 1) - 1
  let F (n : ℕ) := w ^ n * u ^ (n ^ 2)
  have hv (n : ℕ) : F (n + 1) - F n = v n * F n := by
    unfold F v
    rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add, pow_succ w]; ring
  have hl (n : ℕ) (_ : s < n) (h : n ≤ s + X + 1) : ‖w - 1‖ / 2 ≤ ‖v n‖ := by
    have h1 := norm_sub_norm_le (w - 1) (v n)
    unfold v at *
    rw [sub_sub_sub_cancel_right, norm_sub_rev w (w * u ^ (2 * n + 1)),
      ← mul_sub_one, norm_mul, hw, one_mul] at h1
    have h2 := norm_pow_sub_one hu (2 * n + 1)
    push_cast at h2
    have hn : (n : ℝ) ≤ s + X + 1 := by exact_mod_cast h
    linarith only [h1, h2, hlt, mul_le_mul_of_nonneg_right hn (norm_nonneg (u - 1))]
  have hd (n : ℕ) : X * ‖v (n + 1) - v n‖ ≤ 2 * (‖w - 1‖ / 2) := by
    unfold v
    rw [sub_sub_sub_cancel_right, ← mul_sub, norm_mul, hw, one_mul,
      show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega,
        pow_add, ← mul_sub_one, norm_mul, norm_pow, hu, one_pow,
      one_mul]
    have h2 := norm_pow_sub_one hu 2
    norm_num at h2
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X : (0 : ℝ) ≤ X), hlt,
      mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) (norm_nonneg (u - 1)), norm_nonneg (u - 1),
      mul_nonneg (Nat.cast_nonneg X : (0 : ℝ) ≤ X) (norm_nonneg (u - 1))]
  have h := phase_first (by exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) two_pos)
    (by intro i; simp only [F, norm_mul, norm_pow, hw, hu, one_pow, mul_one]) hv hl hd
  change ‖w - 1‖ * ‖∑ n ∈ Ioc s (s + X), F n‖ ≤ 8
  linarith only [h]

private noncomputable def chirp (n : ℕ) [NeZero n] (c : ℕ) (k : ZMod n) :=
  ∑ x : ZMod n, stdAddChar ((c : ZMod n) * x ^ 2 + k * x)

private lemma chirp_bound {n c : ℕ} [NeZero n] (hc : c.Coprime n) (k : ZMod n) :
    ‖chirp n c k‖ ≤ Real.sqrt (2 * (n : ℝ)) := by
  let f (x : ZMod n) := stdAddChar ((c : ZMod n) * x ^ 2 + k * x)
  let v (j : ℕ) := ∑ y : ZMod n, f (y + j) * conj (f y)
  have he : (↑(‖chirp n c k‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ range n, v j := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', chirp, map_sum, Fintype.sum_mul_sum,
      sum_comm]
    unfold v; rw [sum_comm (s := range n)]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_zmod_cast n (fun j => f (y + j) * conj (f y))]
    exact (Equiv.sum_comp (Equiv.addLeft y) (fun j => f j * conj (f y))).symm
  let T := (range n).filter fun j => ((2 * j : ℕ) : ZMod n) = 0
  have hz : (∑ j ∈ T, v j) = ∑ j ∈ range n, v j := by
    refine sum_subset (filter_subset _ _) fun j hj h => ?_
    have hne : 2 * (c : ZMod n) * j ≠ 0 := by
      intro he
      apply h
      refine mem_filter.mpr ⟨hj, ?_⟩
      apply ((isUnit_iff_coprime c n).mpr hc).mul_left_cancel
      push_cast; linear_combination he
    have hzero : ∑ y : ZMod n, stdAddChar ((2 * (c : ZMod n) * (j : ZMod n)) * y) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n hne)
    change (∑ y : ZMod n, f (y + j) * conj (f y)) = 0
    calc _ = ∑ y : ZMod n, stdAddChar ((2 * (c : ZMod n) * (j : ZMod n)) * y) * f j := by
            refine sum_congr rfl fun y _ => ?_
            unfold f
            rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
            congr 1; ring
      _ = 0 := by rw [← sum_mul, hzero, zero_mul]
  have hv (j : ℕ) (_ : j ∈ T) : ‖v j‖ ≤ n := by
    unfold v f; apply (norm_sum_le _ _).trans; simp [ZMod.card]
  have hcard : T.card ≤ 2 := mul_fiber_bound (Q := n) le_rfl (by decide) 0
  have h := norm_sum_le_of_le _ hv
  rw [hz, ← he, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    sum_const, nsmul_eq_mul] at h
  exact Real.le_sqrt_of_sq_le (h.trans (by gcongr; exact_mod_cast hcard))

private lemma reciprocal_sum (n : ℕ) [NeZero n] :
    ∑ k ∈ (univ : Finset (ZMod n)).erase 0, ((k.valMinAbs.natAbs : ℝ)⁻¹) ≤
      2 * (1 + Real.log n) := by
  let S := (univ : Finset (ZMod n)).erase 0
  let f (k : ZMod n) := k.valMinAbs.natAbs
  have hmap (k : ZMod n) (hk : k ∈ S) : f k ∈ Icc 1 n := by
    have h0 : 0 < f k := Int.natAbs_pos.mpr (mt (valMinAbs_eq_zero k).mp (ne_of_mem_erase hk))
    exact mem_Icc.mpr ⟨h0, (natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)⟩
  have hf (i : ℕ) : (S.filter fun k => f k = i).card ≤ 2 := by
    let T := S.filter fun k => f k = i
    rcases T.eq_empty_or_nonempty with he|he
    · change T.card ≤ _; simp [he]
    obtain ⟨k, hk⟩ := he
    have hsub : T ⊆ {k, - k} := by
      intro j hj
      simp only [mem_insert, mem_singleton]
      exact natAbs_valMinAbs_eq_natAbs_valMinAbs.mp
        ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
    exact (card_le_card hsub).trans (by simpa using card_insert_le k ({ - k} : Finset (ZMod n)))
  have ht : ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ ≤ 1 + Real.log n := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [Finset.mul_sum, ← sum_fiberwise_of_maps_to' hmap (fun i => (i : ℝ)⁻¹)]
  refine sum_le_sum fun i _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf i) (by positivity)

private lemma chirp_invert {n : ℕ} [NeZero n] (c z : ℕ) :
    ∑ k : ZMod n, chirp n c k * stdAddChar (-k) ^ z =
      n * stdAddChar ((c : ZMod n) * (z : ZMod n) ^ 2) := by
  simp only [chirp, Finset.sum_mul]
  rw [sum_comm]
  have he (x : ZMod n) : (∑ k : ZMod n, stdAddChar ((c : ZMod n) * x ^ 2 + k * x) *
      stdAddChar (-k) ^ z) = stdAddChar ((c : ZMod n) * x ^ 2) *
      (if x = z then (n : ℂ) else 0) := by
    have h0 : (∑ k : ZMod n, stdAddChar ((x - (z : ZMod n)) * k)) =
        if x = z then (n : ℂ) else 0 := by
      by_cases hz : x = (z : ZMod n)
      · simp [hz, ZMod.card]
      rw [ite_eq_right hz]
      exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n (sub_ne_zero.mpr hz))
    rw [← h0, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [he, mul_ite, mul_zero]
  simp [mul_comm]

private lemma rational_completion {n c : ℕ} [NeZero n] (hc : c.Coprime n) (s X : ℕ)
    {u : ℂ} (hu : ‖u‖ = 1) (hsmall : (2 * (2 * (s + X + 1) + 1) : ℝ) * ‖u - 1‖ * n ≤ 4) :
    ‖(n : ℂ) * (∑ z ∈ Ioc s (s + X), stdAddChar ((c : ZMod n) * (z : ZMod n) ^ 2) * u ^ (z ^ 2)) -
      gsum n c * (∑ z ∈ Ioc s (s + X), u ^ (z ^ 2))‖ ≤
      Real.sqrt (2 * (n : ℝ)) * (2 * n) * (2 * (1 + Real.log n)) := by
  let f (k : ZMod n) := chirp n c k * ∑ z ∈ Ioc s (s + X), stdAddChar (-k) ^ z * u ^ (z ^ 2)
  have he : (n : ℂ) * (∑ z ∈ Ioc s (s + X),
      stdAddChar ((c : ZMod n) * (z : ZMod n) ^ 2) * u ^ (z ^ 2)) =
      ∑ k : ZMod n, f k := by
    unfold f
    simp_rw [Finset.mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun z _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, chirp_invert]
  have h0 : f 0 = gsum n c * ∑ z ∈ Ioc s (s + X), u ^ (z ^ 2) := by simp [f, chirp, gsum]
  rw [he, ← h0, ← sum_erase_add _ f (mem_univ 0), add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_sum n)
    (by positivity)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hz : 1 ≤ (k.valMinAbs.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (mt (valMinAbs_eq_zero k).mp (ne_of_mem_erase hk))
  have hchar := char_bound (-k)
  rw [natAbs_valMinAbs_neg] at hchar
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hlt : (2 * (2 * (s + X + 1) + 1) : ℝ) * ‖u - 1‖ ≤ ‖stdAddChar (-k) - 1‖ := by
    apply le_of_mul_le_mul_left _ hn; linarith only [hsmall, hchar, hz]
  have hh := phase_sum_bound s X (norm_char (-k)) hu hlt
  unfold f
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (chirp_bound hc k) ?_ (norm_nonneg _) (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith : (0 : ℝ) < k.valMinAbs.natAbs)]
  linarith only [mul_le_mul_of_nonneg_right hchar
    (norm_nonneg (∑ z ∈ Ioc s (s + X), stdAddChar (-k) ^ z * u ^ (z ^ 2))),
    mul_le_mul_of_nonneg_left hh hn.le]

private lemma char_norm_upper {n : ℕ} [NeZero n] (t : ℤ) :
    ‖stdAddChar (t : ZMod n) - 1‖ * n ≤ 16 * (t.natAbs : ℝ) := by
  let z := 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : ‖z‖ * n ≤ 8 * (t.natAbs : ℝ) := by
    unfold z
    rw [norm_div, Complex.norm_natCast, div_mul_cancel₀ _ hn.ne', norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (t : ℝ))]
  by_cases hz : ‖z‖ ≤ 1
  · rw [stdAddChar_coe]
    change ‖Complex.exp z - 1‖ * n ≤ _
    linarith only [mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le hz) hn.le, he]
  have h := norm_sub_le (stdAddChar (t : ZMod n)) 1
  rw [norm_char, norm_one] at h
  linarith only [mul_le_mul_of_nonneg_right h hn.le,
    mul_le_mul_of_nonneg_right (le_of_not_ge hz) hn.le, he]

private lemma split_rational {Q R c : ℕ} [NeZero Q] [NeZero R] (a : ZMod Q) {t : ℤ}
    (he : (a.val : ℤ) * R = (Q : ℤ) * c + t) (h z : ℕ) :
    stdAddChar (a * (z : ZMod Q) ^ 2) ^ h = stdAddChar ((↑(c * h) : ZMod R) * (z : ZMod R) ^ 2) *
      (stdAddChar (t : ZMod (Q * R)) ^ h) ^ (z ^ 2) := by
  have h1 : stdAddChar a = stdAddChar (c : ZMod R) * stdAddChar (t : ZMod (Q * R)) := by
    have h2 := char_scale Q R a.val
    rw [natCast_zmod_val] at h2
    rw [← h2, ← char_scale_eq R Q c (mul_comm Q R), ← AddChar.map_add_eq_mul]
    congr 1
    have hh : (↑(R * a.val : ℕ) : ℤ) = ↑(Q * c : ℕ) + t := by push_cast; rwa [mul_comm (R : ℤ)]
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod (Q * R)) hh
  rw [mul_comm a, ← Nat.cast_pow, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, h1, mul_pow, mul_pow,
    mul_comm (↑(c * h) : ZMod R), ← Nat.cast_pow, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
    Nat.cast_mul, mul_comm (c : ZMod R), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp only [← pow_mul, mul_comm (z ^ 2)]

private lemma wave_at_freq {Q R c h X s : ℕ} [NeZero Q] [NeZero R]
    {a b : ZMod Q} (hc : c.Coprime R)
      (he : (a.val : ℤ) * R = (Q : ℤ) * c + (a * (R : ZMod Q)).valMinAbs)
    (hsmall : (2 * (2 * (s + X + 1) + 1) : ℝ) *
      ‖stdAddChar ((a * (R : ZMod Q)).valMinAbs : ZMod (Q * R)) ^ h - 1‖
          * (↑(R / h.gcd R) : ℝ) ≤ 4) :
    ‖(R : ℂ) * qWave a b s X h - gsum R (c * h) * stdAddChar (-b) ^ h *
      (∑ z ∈ Ioc s (s + X),
          (stdAddChar ((a * (R : ZMod Q)).valMinAbs : ZMod (Q * R)) ^ h) ^ (z ^ 2))‖ ≤
        (R : ℝ) * (Real.sqrt (2 * (↑(R / h.gcd R) : ℝ)) * 4 *
            (1 + Real.log (↑(R / h.gcd R) : ℝ))) := by
  let g := h.gcd R
  let n := R / g
  let d := c * (h / g)
  let u := stdAddChar ((a * (R : ZMod Q)).valMinAbs : ZMod (Q * R)) ^ h
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos R)
  have hr : g ∣ R := Nat.gcd_dvd_right _ _
  have hng : n * g = R := Nat.div_mul_cancel hr
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd (NeZero.pos R) hr) hg
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero g := ⟨hg.ne'⟩
  have hd : d.Coprime n := Nat.coprime_mul_iff_left.mpr
    ⟨hc.of_dvd_right (Nat.div_dvd_of_dvd hr), Nat.coprime_div_gcd_div_gcd hg⟩
  have hdg : g * d = c * h := by
    unfold d
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hscale (m : ℕ) [NeZero m] (hm : n * g = m) : gsum m (g * d) = g * gsum n d := by
    subst m; exact gsum_scale _ _ _
  have heq : qWave a b s X h = stdAddChar (-b) ^ h *
      ∑ z ∈ Ioc s (s + X), stdAddChar ((d : ZMod n) * (z : ZMod n) ^ 2) * u ^ (z ^ 2) := by
    rw [qWave, Finset.mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_pow, split_rational a he, mul_comm _
      (stdAddChar (-b) ^ h), ← hdg, ← Nat.cast_pow, ← Nat.cast_mul, mul_assoc g,
      char_scale_eq n g _ hng.symm, Nat.cast_mul, Nat.cast_pow]
  have hl := rational_completion hd s X (u := u) (by simp [u]) hsmall
  let V := ∑ z ∈ Ioc s (s + X), stdAddChar ((d : ZMod n) * (z : ZMod n) ^ 2) * u ^ (z ^ 2)
  let W := ∑ z ∈ Ioc s (s + X), u ^ (z ^ 2)
  rw [heq, ← hdg, hscale R hng]
  change ‖(R : ℂ) * (stdAddChar (-b) ^ h * V) - g * gsum n d * stdAddChar (-b) ^ h * W‖ ≤ _
  have hR : (R : ℂ) = n * (g : ℂ) := by exact_mod_cast hng.symm
  rw [hR, show (n : ℂ) * g * (stdAddChar (-b) ^ h * V) - g * gsum n d * stdAddChar (-b) ^ h * W =
    stdAddChar (-b) ^ h * (g : ℂ) * ((n : ℂ) * V - gsum n d * W) by ring,
      norm_mul, norm_mul, norm_pow,
    norm_char, one_pow, one_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg g)).trans_eq ?_
  change _ = (R : ℝ) * (Real.sqrt (2 * (n : ℝ)) * 4 * (1 + Real.log n))
  rw [← hng, Nat.cast_mul]; ring

private lemma geom_close {u : ℂ} (hu : ‖u‖ = 1) (m : ℕ) :
    ‖(∑ i ∈ range m, u ^ i) - m‖ ≤ (m : ℝ) ^ 2 * ‖u - 1‖ := by
  have he : ∑ _i ∈ range m, (1 : ℂ) = (m : ℂ) := by simp
  have hb (i : ℕ) (hi : i ∈ range m) : ‖u ^ i - 1‖ ≤ (m : ℝ) * ‖u - 1‖ := by
    have := (mem_range.mp hi).le
    exact (norm_pow_sub_one hu i).trans (by gcongr)
  have h := norm_sum_le_of_le _ hb
  rw [sum_sub_distrib, he, sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← sq] at h
  exact h

private lemma geom_lower {u : ℂ} (hu : ‖u‖ = 1) {m : ℕ} (hm : 2 * m * ‖u - 1‖ ≤ 1) :
    (m : ℝ) * ‖u - 1‖ ≤ 2 * ‖u ^ m - 1‖ := by
  have h := norm_sub_norm_le (m : ℂ) (∑ i ∈ range m, u ^ i)
  rw [norm_sub_rev, Complex.norm_natCast] at h
  have h1 := h.trans (geom_close hu _)
  rw [← geom_sum_mul, norm_mul]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [h1, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private noncomputable def geomErr (u : ℂ) (m : ℕ) := 1 - (∑ i ∈ range m, u ^ i) / (m : ℂ)

private lemma geomErr_norm {u : ℂ} (hu : ‖u‖ = 1) {m : ℕ} (hm : 0 < m) :
    ‖geomErr u m‖ ≤ m * ‖u - 1‖ := by
  have hp : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  conv_lhs => rw [geomErr, ← div_self hp]
  rw [← sub_div, norm_div, norm_sub_rev, Complex.norm_natCast,
    div_le_iff₀ (show (0 : ℝ) < m by exact_mod_cast hm)]
  exact (geom_close hu m).trans_eq (by ring)

private lemma geomErr_step {u : ℂ} (hu : ‖u‖ = 1) {m : ℕ} (hm : 0 < m) (d : ℕ) :
    ‖geomErr u m - geomErr u (m + d)‖ ≤ 2 * d * ‖u - 1‖ := by
  have hp : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmp : ((m : ℂ) + d) ≠ 0 := by exact_mod_cast (show m + d ≠ 0 by omega)
  let E := ∑ i ∈ range d, (u ^ (m + i) - 1)
  have he : ‖E‖ ≤ d * ((m + d : ℝ) * ‖u - 1‖) := by
    have hb (i : ℕ) (hi : i ∈ range d) : ‖u ^ (m + i) - 1‖ ≤ (m + d : ℝ) * ‖u - 1‖ := by
      have := (mem_range.mp hi).le
      refine (norm_pow_sub_one hu (m + i)).trans ?_
      push_cast; gcongr
    simpa [E] using norm_sum_le_of_le _ hb
  have heq : (↑(m + d : ℕ) : ℂ) * (geomErr u m - geomErr u (m + d)) = E + d * geomErr u m := by
    unfold E geomErr
    rw [sum_range_add, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add]
    field_simp; ring
  have h := (congrArg (norm : ℂ → ℝ) heq).trans_le (norm_add_le _ _)
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add] at h
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) + d by positivity)
  linarith only [h, he, mul_le_mul_of_nonneg_left (geomErr_norm hu hm)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d), show 0 ≤ (d : ℝ) ^ 2 * ‖u - 1‖ by positivity]

private lemma slow_phase_first {s X h : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (hx : 0 < X) (hs : X ≤ s)
    (hh : 0 < h) (hδ : 0 < ‖u - 1‖) (hsmall : (2 * (2 * (s + X + 1) + 1) : ℝ) * h * ‖u - 1‖ ≤ 1)
    {Y : ℕ} (hy : Y ≤ X) :
    (X : ℝ) * h * ‖u - 1‖ * ‖∑ z ∈ Ioc s (s + Y), (u ^ h) ^ (z ^ 2)‖ ≤ 4 := by
  let f (z : ℕ) := (u ^ h) ^ (z ^ 2)
  let v (z : ℕ) := (u ^ h) ^ (2 * z + 1) - 1
  have hv (n : ℕ) : f (n + 1) - f n = v n * f n := by
    unfold f v; rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add]; ring
  have hl (n : ℕ) (h1 : s < n) (h2 : n ≤ s + Y + 1) : (X : ℝ) * h * ‖u - 1‖ ≤ ‖v n‖ := by
    have hle : (n : ℝ) ≤ s + X + 1 := by exact_mod_cast (by omega : n ≤ s + X + 1)
    have h0 : 2 * (↑(h * (2 * n + 1) : ℕ) : ℝ) * ‖u - 1‖ ≤ 1 := by
      push_cast
      rw [show 2 * ((h : ℝ) * (2 * n + 1)) = 2 * (2 * n + 1) * h by ring]
      refine le_trans ?_ hsmall; gcongr
    have h' := geom_lower hu h0
    rw [pow_mul] at h'; push_cast at h'
    have hh' : (X : ℝ) ≤ n := by exact_mod_cast (by omega : X ≤ n)
    unfold v
    linarith only [h', mul_le_mul_of_nonneg_right hh' (show 0 ≤ (h : ℝ) * ‖u - 1‖ by positivity),
      show 0 ≤ (h : ℝ) * ‖u - 1‖ by positivity]
  have hd (n : ℕ) : Y * ‖v (n + 1) - v n‖ ≤ 2 * ((X : ℝ) * h * ‖u - 1‖) := by
    unfold v
    rw [sub_sub_sub_cancel_right, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega,
      pow_add, ← mul_sub_one,
      norm_mul, norm_pow, norm_pow, hu, one_pow, one_pow, one_mul, ← pow_mul]
    calc _ ≤ X * (↑(h * 2 : ℕ) * ‖u - 1‖) :=
          mul_le_mul (by exact_mod_cast hy) (norm_pow_sub_one hu _) (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
  exact phase_first (by positivity) (by intro n; simp [hu]) hv hl hd

private noncomputable def phaseModel (u : ℂ) (h z : ℕ) :=
  (u ^ h) ^ ((z + 1) ^ 2) - (u ^ h) ^ (z ^ 2)

private lemma slow_phase_error {s X h F : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (hx : 0 < X)
    (hs : X ≤ s) (hs' : s ≤ F * X) (hh : 0 < h) (hδ : 0 < ‖u - 1‖)
    (hsmall : (2 * (2 * (s + X + 1) + 1) : ℝ) * h * ‖u - 1‖ ≤ 1) :
    ‖(∑ z ∈ Ioc s (s + X), (u ^ h) ^ (z ^ 2)) -
      ((h : ℂ) * (u - 1))⁻¹ * ∑ z ∈ Ioc s (s + X), (2 * (z : ℂ) + 1)⁻¹ * phaseModel u h z‖ ≤
      8 * F + 40 := by
  let f (i : ℕ) := ∑ z ∈ Ioc s (s + (i - (s + 1))), (u ^ h) ^ (z ^ 2)
  let g (z : ℕ) := geomErr u (h * (2 * z + 1))
  let W := (X : ℝ) * h * ‖u - 1‖
  have hw : 0 < W := by unfold W; positivity
  have hf (n : ℕ) (hn : n ≤ s + X + 1) : W * ‖f n‖ ≤ 4 :=
    slow_phase_first hu hx hs hh hδ hsmall (by omega : n - (s + 1) ≤ X)
  have he (z : ℕ) (hz : z ∈ Ioc s (s + X)) :
      (u ^ h) ^ (z ^ 2) - ((h : ℂ) * (u - 1))⁻¹ * ((2 * (z : ℂ) + 1)⁻¹ * phaseModel u h z) =
        g z * (f (z + 1) - f z) := by
    rw [mem_Ioc] at hz
    have h1 : f (z + 1) - f z = (u ^ h) ^ (z ^ 2) := by
      unfold f
      rw [show s + (z + 1 - (s + 1)) = z by omega, show s + (z - (s + 1)) = z - 1 by omega]
      have heq := sum_Ioc_succ_top (show s ≤ z - 1 by omega) (fun i => (u ^ h) ^ (i ^ 2))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ z)] at heq
      rw [heq, add_sub_cancel_left]
    have h2 : phaseModel u h z =
        (∑ i ∈ range (h * (2 * z + 1)), u ^ i) * (u - 1) * (u ^ h) ^ (z ^ 2) := by
      unfold phaseModel
      rw [geom_sum_mul, pow_mul u h (2 * z + 1),
        show (z + 1) ^ 2 = z ^ 2 + (2 * z + 1) by ring, pow_add]
      ring
    have hp : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hz0 : 2 * (z : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * z + 1 ≠ 0 by omega)
    have hu0 := norm_pos_iff.mp hδ
    rw [h1, h2]
    unfold g geomErr
    push_cast; field_simp
  have hstep (z : ℕ) (hz : z ∈ Ioc s (s + X)) :
      X * ‖(g z - g (z + 1)) * f (z + 1)‖ ≤ 16 := by
    have h1 := hf (z + 1) (by have := mem_Ioc.mp hz; omega)
    have h2 := geomErr_step hu (show 0 < h * (2 * z + 1) by positivity) (2 * h)
    rw [show h * (2 * z + 1) + 2 * h = h * (2 * (z + 1) + 1) by ring] at h2
    change ‖g z - g (z + 1)‖ ≤ _ at h2
    push_cast at h2
    rw [norm_mul]
    unfold W at h1
    linarith only [h1, mul_le_mul_of_nonneg_right h2 (show 0 ≤ (X : ℝ) * ‖f (z + 1)‖ by positivity)]
  have htotal : ‖∑ z ∈ Ioc s (s + X), (g z - g (z + 1)) * f (z + 1)‖ ≤ 16 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < X by exact_mod_cast hx)
    have h := sum_le_sum hstep
    rw [← Finset.mul_sum, sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans h
  have hend : ‖g (s + X + 1) * f (s + X + 1)‖ ≤ 8 * F + 24 := by
    have h1 := hf (s + X + 1) le_rfl
    have h2 := geomErr_norm hu (show 0 < h * (2 * (s + X + 1) + 1) by positivity)
    change ‖g (s + X + 1)‖ ≤ _ at h2
    push_cast at h2
    have h3 : 2 * ((s : ℝ) + X + 1) + 1 ≤ (2 * F + 6) * X := by
      have h4 : (s : ℝ) ≤ F * (X : ℝ) := by exact_mod_cast hs'
      have h5 : 1 ≤ (X : ℝ) := by exact_mod_cast hx
      linarith only [h4, h5]
    have h6 : ‖g (s + X + 1)‖ ≤ (2 * F + 6) * W := by
      unfold W; linarith only [h2,
        mul_le_mul_of_nonneg_right h3 (show 0 ≤ (h : ℝ) * ‖u - 1‖ by positivity)]
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_right h6 (norm_nonneg (f (s + X + 1))),
      mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * F + 6 by positivity)]
  have h0 : f (s + 1) = 0 := by simp [f]
  rw [Finset.mul_sum, ← sum_sub_distrib, sum_congr rfl he, shift_parts, h0, mul_zero, sub_zero]
  exact (norm_add_le _ _).trans ((add_le_add hend htotal).trans_eq (by ring))

private lemma harmonic_abel {M : ℕ} (f : ℕ → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ m ≤ M, ‖∑ i ∈ Icc 1 m, f i‖ ≤ B * m) :
    ‖∑ i ∈ Icc 1 M, f i / i‖ ≤ B * (2 + Real.log M) := by
  let F (i : ℕ) := ∑ j ∈ Icc 1 (i - 1), f j
  let g (i : ℕ) := (i : ℂ)⁻¹
  have h1 : F 1 = 0 := by simp [F]
  have h2 (i : ℕ) (hi : i ∈ Icc 1 M) : f i / i = g i * (F (i + 1) - F i) := by
    unfold F g
    rw [Nat.add_sub_cancel, div_eq_mul_inv, mul_comm]
    have he := mem_Icc.mp hi
    have h3 := sum_Icc_succ_top (show 1 ≤ i - 1 + 1 by omega) f
    rw [Nat.sub_add_cancel he.1] at h3
    rw [h3, add_sub_cancel_left]
  have h3 (i : ℕ) (hi : i ∈ Ioc 0 (0 + M)) :
      ‖(g i - g (i + 1)) * F (i + 1)‖ ≤ B * (i : ℝ)⁻¹ := by
    have hi' := mem_Ioc.mp hi
    have hp : 0 < i := hi'.1
    have hf : ‖F (i + 1)‖ ≤ B * i := by unfold F; rw [Nat.add_sub_cancel]; exact h _ (by omega)
    have hg : g i - g (i + 1) = ((i : ℂ) * (↑(i + 1 : ℕ) : ℂ))⁻¹ := by
      have hne : (i : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      have hne' : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast (show i + 1 ≠ 0 by omega)
      unfold g; push_cast; field_simp; ring
    rw [norm_mul, hg, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
    rw [mul_inv, mul_mul_mul_comm]
    calc _ ≤ (i : ℝ)⁻¹ * B * 1 := by
              gcongr
              rw [inv_mul_le_iff₀ (by positivity), mul_one]; push_cast; linarith
      _ = _ := by ring
  have hh : ‖∑ i ∈ Ioc 0 (0 + M), (g i - g (i + 1)) * F (i + 1)‖ ≤ B * (1 + Real.log M) := by
    refine (norm_sum_le_of_le _ h3).trans ?_
    rw [← Finset.mul_sum, show Ioc 0 (0 + M) = Icc 1 M by ext; simp only [mem_Ioc, mem_Icc]; omega]
    apply mul_le_mul_of_nonneg_left _ hb
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  have ht : ‖g (0 + M + 1) * F (0 + M + 1)‖ ≤ B := by
    rw [norm_mul, zero_add]
    unfold g F
    rw [Nat.add_sub_cancel, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by positivity), mul_comm]
    exact (h _ le_rfl).trans (by gcongr; omega)
  rw [sum_congr rfl h2, show Icc 1 M = Ioc 0 (0 + M) by ext; simp only [mem_Ioc, mem_Icc]; omega,
    shift_parts F g 0 M, h1, mul_zero, sub_zero]
  exact (norm_add_le _ _).trans ((add_le_add ht hh).trans_eq (by ring))

private lemma weighted_phase_abel {s X : ℕ} (hs : X ≤ s) (F : ℕ → ℂ)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ z, ‖F z‖ ≤ B) :
    (X : ℝ) * ‖∑ z ∈ Ioc s (s + X), (2 * (z : ℂ) + 1)⁻¹ * (F (z + 1) - F z)‖ ≤ 2 * B := by
  let g (z : ℕ) := (2 * (z : ℂ) + 1)⁻¹
  have hn (z : ℕ) : ‖g z‖ = (2 * (z : ℝ) + 1)⁻¹ := by
    unfold g; rw [norm_inv, show 2 * (z : ℂ) + 1 = (↑(2 * z + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]
    push_cast; rfl
  have hg (z : ℕ) : ‖g z - g (z + 1)‖ = ‖g z‖ - ‖g (z + 1)‖ := by
    rw [hn, hn, show g z - g (z + 1) =
      (↑((2 * (z : ℝ) + 1)⁻¹ - (2 * (↑(z + 1 : ℕ) : ℝ) + 1)⁻¹) : ℂ) by
      unfold g; push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg]
    rw [sub_nonneg]; gcongr; omega
  have h1 (z : ℕ) (_ : z ∈ Ioc s (s + X)) : ‖(g z - g (z + 1)) * F (z + 1)‖ ≤
      (‖g z‖ - ‖g (z + 1)‖) * B := by
    rw [norm_mul, hg]
    exact mul_le_mul_of_nonneg_left (h _) (by rw [← hg]; positivity)
  have h2 := norm_sum_le_of_le _ h1
  have he : ∑ z ∈ Ioc s (s + X), (‖g z‖ - ‖g (z + 1)‖) = ‖g (s + 1)‖ - ‖g (s + X + 1)‖ := by
    clear hs h2 h1
    induction X with
    | zero => simp
    | succ X ih => rw [← Nat.add_assoc, sum_Ioc_succ_top (by omega), ih]; ring
  rw [← Finset.sum_mul, he] at h2
  have h3 (n : ℕ) : ‖g n * F n‖ ≤ ‖g n‖ * B := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)
  have h4 : X * ‖g (s + 1)‖ ≤ 1 := by
    rw [hn, ← div_eq_mul_inv, div_le_one (by positivity)]
    push_cast; exact_mod_cast (by omega : X ≤ 2 * (s + 1) + 1)
  change (X : ℝ) * ‖∑ z ∈ Ioc s (s + X), g z * (F (z + 1) - F z)‖ ≤ _
  rw [shift_parts]
  have hm := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h3 (s + X + 1)) (h3 (s + 1)))) h2)
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg X : (0 : ℝ) ≤ X),
    mul_le_mul_of_nonneg_right h4 hb]

private noncomputable def partWave {r q : ℕ} [NeZero r] [NeZero q] (c : ℕ)
    (b : ZMod q) (u : ℂ) (z h : ℕ) := gsum r (c * h) * stdAddChar (-b) ^ h * (u ^ h) ^ (z ^ 2)

private lemma cut_point {r : ℕ} (hr : 0 < r) : ∃ J : ℕ, r ≤ J ^ 5 ∧ J ^ 5 ≤ 32 * r := by
  have h : ∃ j : ℕ, r ≤ j ^ 5 := ⟨r, Nat.le_self_pow (by decide) _⟩
  let j := Nat.find h
  have hj : r ≤ j ^ 5 := Nat.find_spec h
  refine ⟨j, hj, ?_⟩
  by_cases h1 : j ≤ 1
  · exact (Nat.pow_le_pow_left h1 5).trans (by norm_num; omega)
  have ht : (j - 1) ^ 5 < r := lt_of_not_ge (Nat.find_min h (show j - 1 < j by omega))
  calc _ ≤ (2 * (j - 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ = 32 * (j - 1) ^ 5 := by rw [mul_pow]; norm_num
    _ ≤ _ := by omega

private lemma partial_hi {r c J N Y : ℕ} [NeZero r] (hc : c.Coprime r)
    (hj : r ≤ J ^ 5) (hy : Y ≤ N) {L : ℝ} (hL : 1 ≤ L) (hgb : gaussBudget N ≤ L)
    (b : ZMod Q) (t : ℤ) (P : ℕ → Prop) [DecidablePred P] (z : ℕ) :
    ‖∑ h ∈ Icc 1 Y with J < h ∧ P (h.gcd r),
      partWave (r:=r) c b (stdAddChar (t : ZMod (Q * r))) z h‖ ≤ 4 * L * Real.sqrt r * Y := by
  let y := (↑(r * (-b).val : ℕ) : ZMod (Q * r)) + z ^ 2 • (t : ZMod (Q * r))
  let f (h : ℕ) := gsum r (c * h) * stdAddChar y ^ h
  have he (h : ℕ) : partWave (r:=r) c b (stdAddChar (t : ZMod (Q * r))) z h = f h := by
    unfold f y partWave
    rw [AddChar.map_add_eq_mul, char_scale, natCast_zmod_val, AddChar.map_nsmul_eq_pow,
      mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, mul_comm h (z ^ 2)]
  simp_rw [he]
  by_cases h : Y ≤ J
  · have hs : ((Icc 1 Y).filter fun i => J < i ∧ P (i.gcd r)) = ∅ := by
      ext i; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
    rw [hs, sum_empty, norm_zero]; positivity
  let S (m : ℕ) := (Icc 1 m).filter fun i => P (i.gcd r)
  have hJ : 0 < J := Nat.pos_of_ne_zero (by
    have := NeZero.pos r; intro he; simp [he] at hj; omega)
  have hb (m : ℕ) (hm : J ≤ m) (hm' : m ≤ Y) : ‖∑ i ∈ S m, f i‖ ≤ 2 * L * Real.sqrt r * Y := by
    have ht := gsum_partial hc (hJ.trans_le hm) (hj.trans (Nat.pow_le_pow_left hm _))
      (hm'.trans hy) y P
    rw [Real.sqrt_mul (by norm_num), mul_left_comm] at ht
    have h2 : Real.sqrt 2 ≤ 2 := by apply Real.sqrt_le_iff.mpr; norm_num
    refine ht.trans ?_
    have hg : 0 ≤ gaussBudget N := by
      have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hJ.trans_le (by omega : J ≤ N))
      unfold gaussBudget; positivity
    rw [← mul_assoc (Real.sqrt 2)]
    gcongr
  have heq : ((Icc 1 Y).filter fun i => J < i ∧ P (i.gcd r)) = S Y \ S J := by
    ext i; simp only [S, mem_filter, mem_Icc]; grind
  have hs : S J ⊆ S Y := filter_subset_filter _ (Icc_subset_Icc le_rfl (by omega))
  rw [heq, sum_sdiff_eq_sub hs]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (hb Y (by omega) le_rfl) (hb J le_rfl (by omega))).trans_eq (by ring)

private lemma harmonic_hi {r c J N K : ℕ} [NeZero r] (hc : c.Coprime r)
    (hj : r ≤ J ^ 5) (hk : K ≤ N) {L : ℝ} (hL : 1 ≤ L) (hgb : gaussBudget N ≤ L)
    (hlog : 2 + Real.log K ≤ L) (b : ZMod Q) (t : ℤ) (P : ℕ → Prop) [DecidablePred P] (z : ℕ) :
    ‖∑ h ∈ Icc 1 K with J < h ∧ P (h.gcd r),
      partWave (r:=r) c b (stdAddChar (t : ZMod (Q * r))) z h / h‖ ≤ 4 * L ^ 2 * Real.sqrt r := by
  let f (h : ℕ) := if J < h ∧ P (h.gcd r) then
    partWave (r:=r) c b (stdAddChar (t : ZMod (Q * r))) z h else 0
  have hb (m : ℕ) (hm : m ≤ K) : ‖∑ h ∈ Icc 1 m, f h‖ ≤ 4 * L * Real.sqrt r * m := by
    unfold f; rw [← sum_filter]; exact partial_hi hc hj (hm.trans hk) hL hgb b t P z
  have h := harmonic_abel f (by positivity) hb
  simp only [f, ite_div, zero_div, ← sum_filter] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring))

private lemma phase_model_sum {s X : ℕ} (hs : X ≤ s) (A : ℕ → ℂ) (u : ℂ) (S : Finset ℕ)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ z : ℕ, ‖∑ i ∈ S, A i * (u ^ i) ^ (z ^ 2) / i‖ ≤ B) :
    (X : ℝ) * ‖u - 1‖ * ‖∑ i ∈ S, A i * (((i : ℂ) * (u - 1))⁻¹ *
      ∑ z ∈ Ioc s (s + X), (2 * (z : ℂ) + 1)⁻¹ * phaseModel u i z)‖ ≤ 2 * B := by
  by_cases h0 : u = 1
  · simp [h0, hb]
  have hu : u - 1 ≠ 0 := sub_ne_zero.mpr h0
  rw [mul_assoc, ← norm_mul, Finset.mul_sum]
  let F (z : ℕ) := ∑ i ∈ S, A i * (u ^ i) ^ (z ^ 2) / i
  have he : ∑ i ∈ S, (u - 1) * (A i * (((i : ℂ) * (u - 1))⁻¹ *
      ∑ z ∈ Ioc s (s + X), (2 * (z : ℂ) + 1)⁻¹ * phaseModel u i z)) =
      ∑ z ∈ Ioc s (s + X), (2 * (z : ℂ) + 1)⁻¹ * (F (z + 1) - F z) := by
    unfold F
    simp_rw [← sum_sub_distrib, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
    rw [mul_inv, phaseModel]
    simp only [div_eq_mul_inv]
    have h1 : (u - 1) * (u - 1)⁻¹ = 1 := mul_inv_cancel₀ hu
    linear_combination (A i * (i : ℂ)⁻¹ * (2 * (z : ℂ) + 1)⁻¹ *
      ((u ^ i) ^ ((z + 1) ^ 2) - (u ^ i) ^ (z ^ 2))) * h1
  rw [he]
  exact weighted_phase_abel hs F hb h

private noncomputable def bigTerm {r : ℕ} [NeZero r] (c : ℕ) (b : ZMod Q) (u : ℂ) (s X h : ℕ) :=
  gsum r (c * h) * stdAddChar (-b) ^ h * (∑ z ∈ Ioc s (s + X), (u ^ h) ^ (z ^ 2))

private lemma gsum_triv {r : ℕ} [NeZero r] (c : ℕ) : ‖gsum r c‖ ≤ (r : ℝ) := by
  unfold gsum; apply (norm_sum_le _ _).trans; simp [ZMod.card]

private lemma low_arith {h r L : ℝ} (hr : L ^ 8 ≤ r) (hh : 0 < h) (ht : h ^ 5 ≤ 32 * r)
    (hl : 100000 ≤ L) : 100 * L * h * (Real.sqrt (2 * r) * Real.sqrt h) ≤ r := by
  have hp : 0 < L := by linarith
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  apply le_of_sq_le_sq _ hrp.le
  rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt hh.le]
  suffices h1 : 20000 * L ^ 2 * h ^ 3 ≤ r by
    linarith only [mul_le_mul_of_nonneg_left h1 hrp.le]
  by_cases hb : 800 * L ≤ h
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ L ^ 2 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) hrp.le]
  calc _ ≤ 20000 * L ^ 2 * (800 * L) ^ 3 := by gcongr; linarith
    _ = 10240000000000 * L ^ 5 := by ring
    _ ≤ L ^ 3 * L ^ 5 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [pow_le_pow_left₀ (by norm_num) hl 3]
    _ = L ^ 8 := by ring
    _ ≤ r := hr

private lemma low_term {r c h s X : ℕ} [NeZero r] (hc : c.Coprime r) (b : ZMod Q)
    {u : ℂ} (hu : ‖u‖ = 1) (hx : 0 < X) (hs : X ≤ s) (hh : 0 < h)
    (ht : h ^ 5 ≤ 32 * r) {L : ℝ} (hl : 100000 ≤ L)
    (hphase : (r : ℝ) < L ^ 8 → 400 * L ≤ (X : ℝ) ^ 2 * ‖u - 1‖)
    (hsmall : (2 * (2 * (s + X + 1) + 1) : ℝ) * h * ‖u - 1‖ ≤ 1) :
    ‖bigTerm (r:=r) c b u s X h‖ ≤ (r : ℝ) * X / (100 * L) * (h : ℝ)⁻¹ := by
  have hLp : 0 < L := by linarith
  have hhp : (0 : ℝ) < h := by exact_mod_cast hh
  unfold bigTerm
  rw [norm_mul, norm_mul, norm_pow, norm_char, one_pow, mul_one, ← div_eq_mul_inv,
    le_div_iff₀ hhp, le_div_iff₀ (by positivity)]
  let T := ‖∑ z ∈ Ioc s (s + X), (u ^ h) ^ (z ^ 2)‖
  change ‖gsum r (c * h)‖ * T * h * (100 * L) ≤ _
  rcases le_or_gt (L ^ 8) (r : ℝ) with hr | hr
  · have hg := (gsum_at_gcd hc h).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Nat.cast_le.mpr (Nat.gcd_le_left r hh))) (Real.sqrt_nonneg _))
    have hT : T ≤ X := by unfold T; apply (norm_sum_le _ _).trans; simp [hu]
    have h1 := low_arith hr hhp (by exact_mod_cast ht) hl
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hg hT (norm_nonneg _) (by positivity))
      (show 0 ≤ (h : ℝ) * (100 * L) by positivity),
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg X : (0 : ℝ) ≤ X)]
  have hp := hphase hr
  have hδ : 0 < ‖u - 1‖ := by
    by_contra! he; have hz := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (X : ℝ)) he; linarith
  have hf : (X : ℝ) * h * ‖u - 1‖ * T ≤ 4 := slow_phase_first hu hx hs hh hδ hsmall le_rfl
  have htriv := gsum_triv (r:=r) (c * h)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < X * ‖u - 1‖ by positivity)
  linarith only [mul_le_mul_of_nonneg_right hf
    (show 0 ≤ ‖gsum r (c * h)‖ * (100 * L) by positivity),
    mul_le_mul_of_nonneg_right htriv (show 0 ≤ 400 * L by positivity),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

private lemma low_sum {r c s X K J : ℕ} [NeZero r] (hc : c.Coprime r) (b : ZMod Q)
    {u : ℂ} (hu : ‖u‖ = 1) (hx : 0 < X) (hs : X ≤ s)
    (hj : J ^ 5 ≤ 32 * r) {L : ℝ} (hl : 100000 ≤ L) (hk : 1 + Real.log K ≤ L)
    (hphase : (r : ℝ) < L ^ 8 → 400 * L ≤ (X : ℝ) ^ 2 * ‖u - 1‖)
    {S : Finset ℕ} (hsub : S ⊆ Icc 1 K) (hlo : ∀ h ∈ S, h ≤ J)
    (hsmall : ∀ h ∈ S, (2 * (2 * (s + X + 1) + 1) : ℝ) * h * ‖u - 1‖ ≤ 1) :
    ‖∑ h ∈ S, bigTerm (r:=r) c b u s X h‖ ≤ (r : ℝ) * X / 100 := by
  have hp : 0 < L := by linarith
  have hh (h : ℕ) (hm : h ∈ S) := low_term hc b hu hx hs (mem_Icc.mp (hsub hm)).1
    ((Nat.pow_le_pow_left (hlo h hm) 5).trans hj) hl hphase (hsmall _ hm)
  have h := norm_sum_le_of_le _ hh
  rw [← Finset.mul_sum] at h
  have hsum : ∑ h ∈ S, (h : ℝ)⁻¹ ≤ L := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      (harmonic_le_one_add_log K).trans hk
  exact h.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp))

private lemma high_large {r c J N K M X s : ℕ} [NeZero r] (hc : c.Coprime r)
    (hj : r ≤ J ^ 5) (hk : K ≤ N) {L : ℝ} (hL : 100000 ≤ L) (hgb : gaussBudget N ≤ L)
    (b : ZMod Q) (t : ℤ) (P : ℕ → Prop) [DecidablePred P] (hKM : K ≤ M)
    (hlarge : L ^ 8 * M ^ 2 ≤ (r : ℝ)) :
    ‖∑ h ∈ Icc 1 K with J < h ∧ P (h.gcd r),
      bigTerm (r:=r) c b (stdAddChar (t : ZMod (Q * r))) s X h‖ ≤ (r : ℝ) * X / 100 := by
  let u := stdAddChar (t : ZMod (Q * r))
  have hp : 1 ≤ L := by linarith
  have hb (z : ℕ) (_ : z ∈ Ioc s (s + X)) := partial_hi hc hj hk hp hgb b t P z
  have h := norm_sum_le_of_le _ hb
  rw [sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul] at h
  unfold bigTerm
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  have hr : 400 * L * K ≤ Real.sqrt r := by
    have h1 : 400 * L ≤ L ^ 4 := by
      have h3 : 400 ≤ L ^ 3 := (by linarith : 400 ≤ L).trans (le_self_pow₀ hp (by decide))
      rw [show L ^ 4 = L ^ 3 * L by ring]; gcongr
    calc 400 * L * K ≤ L ^ 4 * M := by gcongr
      _ ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul]; exact hlarge)
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (X : ℝ) * Real.sqrt r by positivity),
    congrArg (fun a => (X : ℝ) * a) (Real.sq_sqrt (Nat.cast_nonneg r))]

private lemma high_small {r c J N K M X s F : ℕ} [NeZero r] (hc : c.Coprime r)
    (hj : r ≤ J ^ 5) (hk : K ≤ N) {L : ℝ} (hL : 100000 ≤ L) (hgb : gaussBudget N ≤ L)
    (hlog : 2 + Real.log K ≤ L) (b : ZMod Q) (t : ℤ) (P : ℕ → Prop) [DecidablePred P]
    (hKM : K ≤ M) (hx : 0 < X) (hs : X ≤ s) (hs' : s ≤ F * X) (hF : 8 * (F : ℝ) + 40 ≤ L)
    (hXM : 100 * L * M ≤ (X : ℝ))
    (hδ : 0 < ‖stdAddChar (t : ZMod (Q * r)) - 1‖)
    (hder : 800 * L ^ 2 * Real.sqrt r ≤ (X : ℝ) ^ 2 * ‖stdAddChar (t : ZMod (Q * r)) - 1‖ * r)
    (hsmall : ∀ h ∈ Icc 1 K, P (h.gcd r) →
      (2 * (2 * (s + X + 1) + 1) : ℝ) * h * ‖stdAddChar (t : ZMod (Q * r)) - 1‖ ≤ 1) :
    ‖∑ h ∈ Icc 1 K with J < h ∧ P (h.gcd r),
      bigTerm (r:=r) c b (stdAddChar (t : ZMod (Q * r))) s X h‖ ≤ 2 * (r : ℝ) * X / 100 := by
  let S := (Icc 1 K).filter fun h => J < h ∧ P (h.gcd r)
  let u := stdAddChar (t : ZMod (Q * r))
  let A (h : ℕ) := gsum r (c * h) * stdAddChar (-b) ^ h
  let V (h : ℕ) := A h * (((h : ℂ) * (u - 1))⁻¹ *
      ∑ z ∈ Ioc s (s + X), (2 * (z : ℂ) + 1)⁻¹ * phaseModel u h z)
  have hp : 1 ≤ L := by linarith
  have hb (z : ℕ) := harmonic_hi hc hj hk hp hgb hlog b t P z
  have hmain : ‖∑ h ∈ S, V h‖ ≤ (r : ℝ) * X / 100 := by
    have hv := phase_model_sum (X:=X) hs A u S (by positivity : 0 ≤ 4 * L ^ 2 * Real.sqrt r) hb
    change X * ‖u - 1‖ * ‖∑ h ∈ S, V h‖ ≤ _ at hv
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < X * ‖u - 1‖ from mul_pos (by positivity) hδ)
    change _ ≤ (X : ℝ) ^ 2 * ‖u - 1‖ * r at hder
    linarith only [hv, hder]
  have he (h : ℕ) (hh : h ∈ S) : ‖bigTerm (r:=r) c b u s X h - V h‖ ≤ r * L := by
    obtain ⟨hh', _, hhP⟩ := mem_filter.mp hh
    have herr := slow_phase_error (norm_char _) hx hs hs' (mem_Icc.mp hh').1 hδ (hsmall h hh' hhP)
    unfold V A bigTerm
    rw [← mul_sub, norm_mul, norm_mul, norm_pow, norm_char, one_pow, mul_one]
    exact mul_le_mul (gsum_triv _) (herr.trans hF) (norm_nonneg _) (Nat.cast_nonneg r)
  have hu := norm_sum_le_of_le S he
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hu
  have hcard : (S.card : ℝ) ≤ M := by
    exact_mod_cast (show S.card ≤ M from (card_le_card (filter_subset _ _)).trans
      (by simpa using hKM : (Icc 1 K).card ≤ M))
  have htot := (norm_sub_norm_le _ _).trans hu
  change ‖∑ h ∈ S, bigTerm (r:=r) c b u s X h‖ ≤ _
  linarith only [htot, hmain, mul_le_mul_of_nonneg_right hcard (show 0 ≤ (r : ℝ) * L by positivity),
    mul_le_mul_of_nonneg_left hXM (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

private lemma main_wave {r c N K M X s F : ℕ} [NeZero r] (hc : c.Coprime r)
    (hk : K ≤ N) {L : ℝ} (hL : 100000 ≤ L) (hgb : gaussBudget N ≤ L)
    (hlog : 2 + Real.log K ≤ L) (b : ZMod Q) (t : ℤ) (P : ℕ → Prop) [DecidablePred P]
    (hKM : K ≤ M) (hM : 1 ≤ M) (hx : 0 < X) (hs : X ≤ s) (hs' : s ≤ F * X)
      (hF : 8 * (F : ℝ) + 40 ≤ L)
    (hXM : 100 * L * M ≤ (X : ℝ))
    (halt : L ^ 8 * M ^ 2 ≤ (r : ℝ)
        ∨ L ^ 20 * M ≤ (X : ℝ) ^ 2 * ‖stdAddChar (t : ZMod (Q * r)) - 1‖ * r)
    (hsmall : ∀ h ∈ Icc 1 K, P (h.gcd r) →
      (2 * (2 * (s + X + 1) + 1) : ℝ) * h * ‖stdAddChar (t : ZMod (Q * r)) - 1‖ ≤ 1) :
    ‖∑ h ∈ Icc 1 K with P (h.gcd r),
      bigTerm (r:=r) c b (stdAddChar (t : ZMod (Q * r))) s X h‖ ≤ 3 * (r : ℝ) * X / 100 := by
  let u := stdAddChar (t : ZMod (Q * r))
  have h1 : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : 1 ≤ L := by linarith
  obtain ⟨J, hj, hj'⟩ := cut_point (NeZero.pos r)
  let S := (Icc 1 K).filter fun h => h ≤ J ∧ P (h.gcd r)
  let T := (Icc 1 K).filter fun h => J < h ∧ P (h.gcd r)
  have hre : (r : ℝ) < L ^ 8 * M ^ 2 → L ^ 20 * M ≤ (X : ℝ) ^ 2 * ‖u - 1‖ * r :=
    fun h => halt.resolve_left h.not_ge
  have hphase (hr : (r : ℝ) < L ^ 8) : 400 * L ≤ (X : ℝ) ^ 2 * ‖u - 1‖ := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < r by exact_mod_cast NeZero.pos r)
    have h' := hre (hr.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)))
    calc _ ≤ L * L * L ^ 8 := by gcongr; linarith
      _ = L ^ 10 := by ring
      _ ≤ L ^ 20 := pow_le_pow_right₀ h2 (by decide)
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) h1).trans h'
  have hlow := low_sum hc b (norm_char _) hx hs hj' hL (by linarith : 1 + Real.log K ≤ L)
    hphase (S:=S) (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2.1)
    (fun h hm => hsmall h (mem_filter.mp hm).1 (mem_filter.mp hm).2.2)
  have hhigh : ‖∑ h ∈ T, bigTerm (r:=r) c b u s X h‖ ≤ 2 * (r : ℝ) * X / 100 := by
    rcases le_or_gt (L ^ 8 * M ^ 2) (r : ℝ) with hl|hl
    · exact (high_large (X:=X) (s:=s) hc hj hk hL hgb b t P hKM hl).trans (by
        linarith only [show 0 ≤ (r : ℝ) * X by positivity])
    have hv := hre hl
    have hδ : 0 < ‖u - 1‖ := lt_of_le_of_ne (norm_nonneg _) (by
      intro he
      have hz : 0 < L ^ 20 * M := by positivity
      rw [← he, mul_zero, zero_mul] at hv; exact hz.not_ge hv)
    have hr : Real.sqrt r ≤ L ^ 4 * M := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity), mul_pow, ← pow_mul]; exact hl.le
    have hder : 800 * L ^ 2 * Real.sqrt r ≤ (X : ℝ) ^ 2 * ‖u - 1‖ * r := by
      calc _ ≤ L * L ^ 2 * (L ^ 4 * M) := by gcongr; linarith
        _ = L ^ 7 * M := by ring
        _ ≤ L ^ 20 * M := by gcongr; norm_num
        _ ≤ _ := hv
    exact high_small hc hj hk hL hgb hlog b t P hKM hx hs hs' hF hXM hδ hder hsmall
  have heq : ((Icc 1 K).filter fun h => P (h.gcd r)) = S ∪ T := by
    ext i; simp only [S, T, mem_filter, mem_union]
    rcases le_or_gt i J with h|h
    · simp [h, not_lt.mpr h]
    · simp [h, h.not_ge]
  have hd : Disjoint S T := disjoint_left.mpr fun h hs ht =>
    (mem_filter.mp ht).2.1.not_ge (mem_filter.mp hs).2.1
  rw [heq, sum_union hd]
  exact (norm_add_le _ _).trans ((add_le_add hlow hhigh).trans_eq (by ring))

private lemma large_gcd_side {M X R F s h : ℕ} [NeZero R] (hx : 0 < X) (hs : s ≤ F * X)
    (a : ZMod Q) (hh : h ≤ M)
    (hg : 256 * (F + 2) * scaleD X M a R < h.gcd R * X * Q) :
    R / h.gcd R ≤ X ∧
    (2 * (2 * (s + X + 1) + 1) : ℝ) * h
        * ‖stdAddChar ((a * (R : ZMod Q)).valMinAbs : ZMod (Q * R)) - 1‖ *
      (↑(R / h.gcd R) : ℝ) ≤ 1 := by
  let g := h.gcd R
  let n := R / g
  let t := (a * (R : ZMod Q)).valMinAbs
  have hq := NeZero.pos Q
  have hr := NeZero.pos R
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hr
  have hnr : g * n = R := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  change 256 * (F + 2) * (R * Q + M * X ^ 2 * t.natAbs) < g * X * Q at hg
  constructor
  · have hh1 : R * Q ≤ g * X * Q :=
    (le_add_of_nonneg_right (Nat.zero_le (M * X ^ 2 * t.natAbs))).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 256 * (F + 2))).trans hg.le)
    apply (Nat.mul_le_mul_left_iff hg0).mp
    change g * n ≤ _
    rw [hnr]; exact (Nat.mul_le_mul_right_iff hq).mp hh1
  let D := 2 * (2 * (s + X + 1) + 1)
  have hD : D * 16 ≤ 256 * (F + 2) * X := by
    unfold D; linarith only [hs, hx, Nat.zero_le (F * X)]
  have hsmall : D * h * 16 * t.natAbs ≤ g * Q := by
    apply (Nat.mul_le_mul_left_iff hx).mp
    have h1 := Nat.mul_le_mul_right (X * t.natAbs) (Nat.mul_le_mul hD hh)
    linarith only [h1, hg, Nat.zero_le (256 * (F + 2) * (R * Q))]
  have h2 := char_norm_upper (n := Q * R) t
  rw [Nat.cast_mul] at h2
  have hsm : (D : ℝ) * h * 16 * t.natAbs * n ≤ Q * (R : ℝ) := by
    exact_mod_cast ((Nat.mul_le_mul_right n hsmall).trans_eq
      (by rw [mul_right_comm, hnr, mul_comm] :
      g * Q * n = Q * R))
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Q * (R : ℝ) by positivity)
  have heq : (D : ℝ) = 2 * (2 * (s + X + 1) + 1) := by unfold D; push_cast; rfl
  rw [← heq]
  change (D : ℝ) * h * ‖stdAddChar (t : ZMod (Q * R)) - 1‖ * n * (Q * R) ≤ _
  linarith only [hsm, mul_le_mul_of_nonneg_left h2 (show 0 ≤ (D : ℝ) * h * n by positivity)]

private lemma phase_alt {R X M : ℕ} [NeZero R] {a : ZMod Q} (ha : IsUnit a) {L : ℝ}
    (hl : 1 ≤ L) (hq : L ^ 20 * M ^ 2 ≤ (Q : ℝ)) (hx : L ^ 20 * M * Q ≤ (X : ℝ) ^ 2) :
    L ^ 8 * M ^ 2 ≤ (R : ℝ) ∨ L ^ 20 * M ≤ (X : ℝ) ^ 2 *
      ‖stdAddChar ((a * (R : ZMod Q)).valMinAbs : ZMod (Q * R)) - 1‖ * R := by
  let t := (a * (R : ZMod Q)).valMinAbs
  by_cases he : t = 0
  · left
    have h0 : (R : ZMod Q) = 0 :=
      ha.mul_left_cancel (by rw [mul_zero]; exact (valMinAbs_eq_zero _).mp he)
    have h1 := Nat.le_of_dvd (NeZero.pos R) ((natCast_eq_zero_iff _ _).mp h0)
    exact le_trans (by gcongr; norm_num : L ^ 8 * M ^ 2 ≤ L ^ 20 * M ^ 2)
      (hq.trans (by exact_mod_cast h1))
  right
  have ht : ((t : ZMod (Q * R))).valMinAbs = t := by
    apply (valMinAbs_spec _ _).mpr
    have h1 := (a * (R : ZMod Q)).valMinAbs_mem_Ioc
    change -(Q : ℤ) < t * 2 ∧ t * 2 ≤ Q at h1
    have h2 := Nat.le_mul_of_pos_right Q (NeZero.pos R)
    exact ⟨rfl, by omega, by omega⟩
  have h1 := char_bound (t : ZMod (Q * R))
  rw [ht, Nat.cast_mul] at h1
  have hp : 1 ≤ (t.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr he
  have h2 : 1 ≤ Q * (R : ℝ) * ‖stdAddChar (t : ZMod (Q * R)) - 1‖ := by linarith
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Q by exact_mod_cast NeZero.pos Q)
  change _ ≤ Q * ((X : ℝ) ^ 2 * ‖stdAddChar (t : ZMod (Q * R)) - 1‖ * R)
  linarith only [hx, mul_le_mul_of_nonneg_left h2 (sq_nonneg (X : ℝ))]

private lemma error_size {M X : ℕ} {L : ℝ} (hl : 100000 ≤ L)
    (hx : L ^ 6 * M ≤ Real.sqrt X) :
    (M : ℝ) * (Real.sqrt (2 * X) * 4 * L) ≤ X / 100 := by
  have h1 : 1 ≤ L := by linarith
  have h2 : 800 * L ≤ L ^ 6 := by
    have : (800 : ℝ) ≤ L ^ 5 := (by linarith : 800 ≤ L).trans (le_self_pow₀ h1 (by decide))
    rw [show L ^ 6 = L ^ 5 * L by ring]; gcongr
  have hs := (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg M : (0 : ℝ) ≤ M)).trans hx
  rw [Real.sqrt_mul (by norm_num)]
  have h : Real.sqrt 2 ≤ 2 := by apply Real.sqrt_le_iff.mpr; norm_num
  apply le_trans (b := (M : ℝ) * (2 * Real.sqrt X * 4 * L)) (by gcongr)
  linarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (X : ℝ)),
    Real.sq_sqrt (Nat.cast_nonneg X)]

private lemma resonant_wave {r c N K M X s F : ℕ} [NeZero r] (hc : c.Coprime r)
    (hn : X ≤ N) (hkm : K ≤ M) (hm : 1 ≤ M) (hmx : M ≤ X)
    {L : ℝ} (hl : 100000 ≤ L) (hgb : gaussBudget N ≤ L) (hlog : 2 + Real.log N ≤ L)
    (hs : X ≤ s) (hs' : s ≤ F * X) (hF : (↑(256 * (F + 2) : ℕ) : ℝ) ≤ L)
    (hq : L ^ 20 * M ^ 2 ≤ (Q : ℝ)) (hx : L ^ 20 * M * Q ≤ (X : ℝ) ^ 2)
    (hXM : 100 * L * M ≤ (X : ℝ)) (hXM' : L ^ 6 * M ≤ Real.sqrt X)
    {a : ZMod Q} (ha : IsUnit a) (he : (a.val : ℤ) * r = (Q : ℤ) * c + (a * (r : ZMod Q)).valMinAbs)
    (b : ZMod Q) :
    ‖∑ h ∈ Icc 1 K with 256 * (F + 2) * scaleD X M a r < h.gcd r * X * Q, qWave a b s X h‖ ≤
      4 * (X : ℝ) / 100 := by
  let t := (a * (r : ZMod Q)).valMinAbs
  let u := stdAddChar (t : ZMod (Q * r))
  let P (g : ℕ) := 256 * (F + 2) * scaleD X M a r < g * X * Q
  let S := (Icc 1 K).filter fun h => P (h.gcd r)
  let W (h : ℕ) := bigTerm (r:=r) c b u s X h
  have hL : 1 ≤ L := by linarith
  have hxp := hm.trans hmx
  have hKN := hkm.trans (hmx.trans hn)
  have hklog : 2 + Real.log K ≤ L := by
    rcases Nat.eq_zero_or_pos K with h|h
    · rw [h, Nat.cast_zero, Real.log_zero]; linarith
    exact le_trans (by gcongr) hlog
  have hn1 (h : ℕ) : 0 < r / h.gcd r := Nat.div_pos (Nat.gcd_le_right _ (NeZero.pos r))
    (Nat.gcd_pos_of_pos_right _ (NeZero.pos r))
  have hside (h : ℕ) (hh : h ∈ Icc 1 K) (hp : P (h.gcd r)) :=
    large_gcd_side (R := r) hxp hs' a ((mem_Icc.mp hh).2.trans hkm) hp
  have hsmall (h : ℕ) (hh : h ∈ Icc 1 K) (hp : P (h.gcd r)) :
      (2 * (2 * (s + X + 1) + 1) : ℝ) * h * ‖u - 1‖ ≤ 1 := by
    have hle : 1 ≤ (↑(r / h.gcd r) : ℝ) := by exact_mod_cast hn1 h
    exact (le_mul_of_one_le_right (by positivity) hle).trans (hside h hh hp).2
  have hF' : 8 * (F : ℝ) + 40 ≤ L := by push_cast at hF; linarith [Nat.cast_nonneg (α:=ℝ) F]
  have hb : ‖∑ h ∈ S, W h‖ ≤ 3 * (r : ℝ) * X / 100 := main_wave hc hKN hl hgb hklog b t P
    hkm hm hxp hs hs' hF' hXM (phase_alt ha hL hq hx) hsmall
  have hdiff (h : ℕ) (hh : h ∈ S) : ‖(r : ℂ) * qWave a b s X h - W h‖ ≤
      (r : ℝ) * (Real.sqrt (2 * X) * 4 * L) := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hh
    obtain ⟨h3, h4⟩ := hside h h1 h2
    have ht := mul_le_mul_of_nonneg_right (norm_pow_sub_one (norm_char (t : ZMod (Q * r))) h)
      (show 0 ≤ (2 * (2 * (s + X + 1) + 1) : ℝ) by positivity)
    have haux : (2 * (2 * (s + X + 1) + 1) : ℝ) * ‖u ^ h - 1‖ * (↑(r / h.gcd r) : ℝ) ≤ 4 := by
      change (2 * (2 * (s + X + 1) + 1) : ℝ) * h * ‖u - 1‖ * _ ≤ _ at h4
      change ‖u ^ h - 1‖ * _ ≤ _ * ‖u - 1‖ * _ at ht
      linarith only [mul_le_mul_of_nonneg_right ht
        (Nat.cast_nonneg (r / h.gcd r) : (0 : ℝ) ≤ _), h4]
    refine (wave_at_freq (b:=b) (s:=s) hc he haux).trans ?_
    have hp := hn1 h
    have hlog' : 1 + Real.log (↑(r / h.gcd r) : ℝ) ≤ L := by
      have := Real.log_le_log (show (0 : ℝ) < ↑(r / h.gcd r) by exact_mod_cast hp)
        (show (↑(r / h.gcd r) : ℝ) ≤ N by exact_mod_cast h3.trans hn)
      linarith
    gcongr
  have ht := norm_sum_le_of_le _ hdiff
  rw [sum_sub_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul] at ht
  have hsM : (S.card : ℝ) ≤ M := by
    exact_mod_cast (show S.card ≤ M from (card_le_card (filter_subset _ _)).trans
      (by simpa using hkm : (Icc 1 K).card ≤ M))
  have he' := (norm_sub_norm_le _ _).trans ht
  rw [norm_mul, Complex.norm_natCast] at he'
  change ‖∑ h ∈ S, qWave a b s X h‖ ≤ _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r by exact_mod_cast NeZero.pos r)
  linarith only [he', hb, mul_le_mul_of_nonneg_left (error_size hl hXM')
    (Nat.cast_nonneg r : (0 : ℝ) ≤ r), mul_le_mul_of_nonneg_right hsM
    (show 0 ≤ (r : ℝ) * (Real.sqrt (2 * X) * 4 * L) by positivity)]

private lemma major_gap {N M X s F A k R c : ℕ} [NeZero R] (hc : c.Coprime R)
    (hn : X ≤ N) (hm : 8 * A ^ 2 < M) (ha1 : 1 ≤ A) (ham : A ≤ M) (hk : M ^ 5 ≤ A ^ k)
    {L : ℝ} (hl : 100000 ≤ L) (hgb : gaussBudget N ≤ L) (hlog : 2 + Real.log N ≤ L)
    (hal : (2 : ℝ) ^ k * (1 + Real.log A) ^ (2 ^ k : ℕ) ≤ L)
    (hs : X ≤ s) (hs' : s ≤ F * X) (hF : (↑(256 * (F + 2) : ℕ) : ℝ) ≤ L)
    (hq : L ^ 20 * M ^ 2 ≤ (Q : ℝ)) (hx : L ^ 20 * M * Q ≤ (X : ℝ) ^ 2)
    (hXM : L ^ 20 * M ^ 2 ≤ (X : ℝ))
    {a : ZMod Q} (ha : IsUnit a) (he : (a.val : ℤ) * R = (Q : ℤ) * c + (a * (R : ZMod Q)).valMinAbs)
    (hr : nearDen X M (2 * A) a R) (b : ZMod Q) (K : ℕ) (hK : K ≤ M) :
    ‖∑ h ∈ Icc 1 K, qWave a b s X h‖ ≤ (X : ℝ) / 8 := by
  have hM : 1 ≤ M := ha1.trans ham
  have h1 : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : 1 ≤ L := by linarith
  have h3 : 100 * L * M ≤ (X : ℝ) := by
    calc _ ≤ L * L * (M : ℝ) ^ 2 := by gcongr <;> nlinarith
      _ ≤ L ^ 20 * (M : ℝ) ^ 2 := by rw [← sq]; gcongr; norm_num
      _ ≤ _ := hXM
  have h4 : L ^ 6 * M ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ← pow_mul]; exact le_trans (by gcongr; norm_num) hXM
  have hmx : M ≤ X := by
    have : (M : ℝ) ≤ X :=
      (le_mul_of_one_le_left (by positivity) (show 1 ≤ 100 * L by linarith)).trans h3
    exact_mod_cast this
  have hxp : 0 < X := hM.trans hmx
  have hml : 1 + Real.log M ≤ L := by
    have := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hM)
      (show (M : ℝ) ≤ N by exact_mod_cast hmx.trans hn)
    linarith
  have hxl : 1 + Real.log X ≤ L := by
    have := Real.log_le_log (show (0 : ℝ) < X by exact_mod_cast hxp)
      (by exact_mod_cast hn : (X : ℝ) ≤ N)
    linarith
  let B := 256 * (F + 2)
  let U := (Icc 1 K).filter fun h => h.gcd R * X * Q ≤ B * scaleD X M a R
  have hu : U ⊆ Icc 1 M := (filter_subset _ _).trans (Icc_subset_Icc le_rfl hK)
  have hu' := regular_wave s b hxp hm ha1 ham hk hr hc he hu (B:=B)
    (fun _ hh => (mem_filter.mp hh).2) hl hF hml hxl hal h4
  have hv := resonant_wave hc hn hK hM hmx hl hgb hlog hs hs' hF hq hx h3 h4 ha he b
  have heq := sum_filter_add_sum_filter_not (Icc 1 K)
    (fun h => h.gcd R * X * Q ≤ B * scaleD X M a R) (qWave a b s X)
  simp only [not_le] at heq
  rw [← heq]
  exact (norm_add_le _ _).trans ((add_le_add hu' hv).trans (by linarith [Nat.cast_nonneg (α:=ℝ) X]))

private lemma major_budget_aux (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∃ L : ℝ, 100000 ≤ L ∧
      (40 + 2 ^ 51 : ℝ) * (1 + Real.log N) ^ d ≤ L ∧ 2 + Real.log N ≤ L ∧
      (↑(256 * (256 * rootFactor N + 1 + 2) : ℕ) : ℝ) ≤ L ∧
      4 * L ^ 20 ≤ Real.log N ^ C := by
  let c := 6 * (1 / Real.log 2 + 1)
  let B := 256 * (256 * (2 + 4 * c ^ 2) + 1 + 2)
  have hlog : ∀ᶠ N : ℕ in atTop, max (max 100000 B) ((40 + 2 ^ 51 : ℝ) * 2 ^ d) ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨(↑((d + 1) * 20 + 1 : ℕ) : ℝ), by positivity, ?_⟩
  filter_upwards [hlog] with N hN
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hN
  obtain ⟨h₀, hB⟩ := max_le_iff.mp h₁
  have hL : 1 ≤ Real.log N := by linarith
  have hL1 : Real.log N ^ 2 ≤ Real.log N ^ d := pow_le_pow_right₀ hL hd
  have hL2 : Real.log N ^ d ≤ Real.log N ^ (d + 1) := pow_le_pow_right₀ hL (by omega)
  have hL3 : 1 ≤ Real.log N ^ 2 := one_le_pow₀ hL
  have hL4 : 2 + Real.log N ≤ Real.log N ^ 2 := by nlinarith
  have hL5 : 0 < Real.log N := by linarith
  refine ⟨Real.log N ^ (d + 1), by linarith, ?_, by linarith, ?_, ?_⟩
  · calc _ ≤ (40 + 2 ^ 51 : ℝ) * (2 * Real.log N) ^ d := by gcongr; linarith
      _ = (40 + 2 ^ 51 : ℝ) * 2 ^ d * Real.log N ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by rw [pow_succ' _ d]; gcongr
  · have hc : 6 * ((Nat.log 2 N : ℝ) + 1) ≤ c * Real.log N := by
      have h := Real.natLog_le_logb N 2
      rw [Real.logb, Nat.cast_ofNat, div_eq_mul_inv] at h
      dsimp [c]; rw [one_div]; linarith
    have hu : (rootFactor N : ℝ) ≤ (2 + 4 * c ^ 2) * Real.log N ^ 2 := by
      unfold rootFactor; push_cast
      linarith only [pow_le_pow_left₀ (by positivity) hc 2, hL3]
    have hb : 0 ≤ B := by unfold B; positivity
    calc _ ≤ B * Real.log N ^ 2 := by
            push_cast; unfold B; linarith only [hu, hL3]
      _ ≤ Real.log N * Real.log N ^ d := by gcongr
      _ = _ := (pow_succ' _ d).symm
  · rw [Real.rpow_natCast, pow_succ' _ ((d + 1) * 20), pow_mul _ (d + 1) 20]
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma major_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∃ L : ℝ, 100000 ≤ L ∧
      gaussBudget N ≤ L ∧ 2 + Real.log N ≤ L ∧
      (↑(256 * (256 * rootFactor N + 1 + 2) : ℕ) : ℝ) ≤ L ∧
      4 * L ^ 20 ≤ Real.log N ^ C :=
  major_budget_aux (2 ^ 50) (by decide)

private lemma major_size {P H Q X A : ℕ} (hQ : 0 < Q) (hH : 2 ≤ H)
    (hp : 1000000000 ≤ P) (hsq : P * H * Q ≤ X ^ 2) (hx' : X ^ 2 ≤ 2304 * H ^ 3 * Q)
    (ha : 1 ≤ A) (ha' : A ^ 10 ≤ 2048 * H) : 8 * A ^ 2 < 2 * H := by
  have hp2 : P ≤ 2304 * H ^ 2 := by
    apply (Nat.mul_le_mul_right_iff (show 0 < H * Q from Nat.mul_pos (by omega) hQ)).mp
    linarith only [hsq, hx']
  by_contra! h
  have h8 : A ^ 8 ≤ 8192 := by
    apply (Nat.mul_le_mul_right_iff (show 0 < A ^ 2 by positivity)).mp
    linarith only [ha', h]
  have h5 : A < 5 := Nat.lt_of_not_ge fun he =>
    (show 8192 < 5 ^ 8 by decide).not_ge ((Nat.pow_le_pow_left he 8).trans h8)
  have hH' : H ≤ 100 := by have := Nat.pow_le_pow_left h5.le 2; omega
  have := Nat.pow_le_pow_left hH' 2
  omega

private lemma major_frequencies {X H P Q N A r : ℕ} [NeZero Q] {L : ℝ}
    (hl : 100000 ≤ L) (hgb : gaussBudget N ≤ L) (hlog : 2 + Real.log N ≤ L)
    (hF : (↑(256 * (256 * rootFactor N + 1 + 2) : ℕ) : ℝ) ≤ L)
    (hp : 4 * L ^ 20 ≤ P) (hqn : Q ≤ N) (hH : 2 ≤ H) (hpq : P * H ^ 2 ≤ Q)
    (hpx : P * H ^ 2 ≤ X) (hsq : P * H * Q ≤ X ^ 2) (hx : X < Q)
    (hx' : X ^ 2 ≤ 2304 * H ^ 3 * Q) {a : ZMod Q} (ha : IsUnit a) (b : ZMod Q)
    {s : ℕ} (hs : X ≤ s) (hs' : s ≤ (256 * rootFactor N + 1) * X)
    (ha1 : 1 ≤ A) (haM : A ≤ 2 * H) (ha' : A ^ 10 ≤ 2048 * H) (hk : (2 * H) ^ 5 ≤ A ^ 50)
    (hr : nearDen X (2 * H) A (2 * a) r) (K : ℕ) (hK : K ≤ 2 * H) :
    ‖∑ h ∈ Icc 1 K, qWave a b s X h‖ ≤ (X : ℝ) / 8 := by
  have hL : 1 ≤ L := by linarith
  have hp' : 1000000000 ≤ P := by
    have h1 := pow_le_pow_right₀ hL (by decide : 2 ≤ 20)
    have h2 := pow_le_pow_left₀ (by norm_num) hl 2
    exact_mod_cast (by linarith : (1000000000 : ℝ) ≤ P)
  have hM := major_size (NeZero.pos Q) hH hp' hsq hx' ha1 ha'
  obtain ⟨R, c, hR, hc, he⟩ := primitive_near hr
  have : NeZero R := ⟨hR.1.ne'⟩
  have han : A ≤ N := haM.trans ((Nat.mul_le_mul_right H hH).trans ((sq H).ge.trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < P)).trans (hpq.trans hqn))))
  have hal : (2 : ℝ) ^ 50 * (1 + Real.log A) ^ (2 ^ 50 : ℕ) ≤ L := by
    have hlA : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast ha1)
    unfold gaussBudget at hgb
    refine le_trans ?_ hgb
    have h1 : (2 : ℝ) ^ 50 ≤ 40 + 2 ^ 51 := by norm_num
    gcongr
  have h1 : L ^ 20 * (↑(2 * H : ℕ) : ℝ) ^ 2 ≤ P * (H : ℝ) ^ 2 := by
    push_cast; linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (H : ℝ))]
  have h2 : L ^ 20 * (↑(2 * H : ℕ) : ℝ) * Q ≤ (X : ℝ) ^ 2 := by
    have h3 : (P : ℝ) * H * Q ≤ (X : ℝ) ^ 2 := by exact_mod_cast hsq
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (H : ℝ) * Q by positivity), h3,
      show 0 ≤ (P : ℝ) * H * Q by positivity]
  exact major_gap hc (hx.le.trans hqn) hM ha1 haM hk hl hgb hlog hal hs hs' hF
    (h1.trans (by exact_mod_cast hpq)) h2 (h1.trans (by exact_mod_cast hpx)) ha he hR b K hK

end MajorArcs

private lemma quadratic_return_major_arc :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, Real.log N ^ C ≤ P →
      ∀ Q H X : ℕ, ∀ [NeZero Q], Q ≤ N → 2 ≤ H → P * H ^ 2 ≤ Q →
        P * H ^ 2 ≤ X → P * H * Q ≤ X ^ 2 → X < Q → X ^ 2 ≤ 2304 * H ^ 3 * Q →
        ∀ a : ZMod Q, IsUnit a → ∀ s : ℕ, X ≤ s →
          s ≤ (256 * rootFactor N + 1) * X →
          ∀ A r : ℕ, 1 ≤ A → A ≤ 2 * H → A ^ 10 ≤ 2048 * H → (2 * H) ^ 5 ≤ A ^ 50 →
            nearDen X (2 * H) A (2 * a) r →
          ∀ b : ZMod Q, ∃ z : ℕ, s < z ∧ z ≤ s + X ∧
            H * (a * (z : ZMod Q) ^ 2 - b).valMinAbs.natAbs ≤ Q := by
  obtain ⟨C, hc, hmajor⟩ := major_budget
  refine ⟨C, hc, ?_⟩
  filter_upwards [hmajor] with N hma P hp Q H X _ hqn hH hpq hpx hsq hx hx' a ha s hs hs'
    A r ha1 haM ha' hk hr b
  obtain ⟨L, hl, hgb, hlog, hF, hpL⟩ := hma
  have hpp : 0 < P := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) (hpL.trans hp) : (0 : ℝ) < P)
  have hxp : 0 < X := (Nat.mul_pos hpp (pow_pos (by omega : 0 < H) 2)).trans_le hpx
  by_contra! hmiss
  have hsigned := signed_bias_of_miss (S := Ioc s (s + X)) (H := H)
    (t := fun z => a * (z : ZMod Q) ^ 2 - b) (B := X / (8 : ℝ)) (by omega)
    (fun z hz => hmiss z (mem_Ioc.mp hz).1 (mem_Ioc.mp hz).2)
    (major_frequencies hl hgb hlog hF (hpL.trans hp) hqn hH hpq hpx hsq hx hx'
      ha b hs hs' ha1 haM ha' hk hr)
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hsigned
  linarith [show (0 : ℝ) < X by exact_mod_cast hxp]

private lemma quadratic_return_high_bias :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, Real.log N ^ C ≤ P →
      ∀ Q H X : ℕ, ∀ [NeZero Q], Q ≤ N → 2 ≤ H → P * H ^ 2 ≤ Q →
        P * H ^ 2 ≤ X → P * H * Q ≤ X ^ 2 → X ≤ Q → X ^ 2 ≤ 2304 * H ^ 3 * Q →
        ∀ a : ZMod Q, IsUnit a → ∀ s : ℕ, X ≤ s →
          (X < Q → s ≤ (256 * rootFactor N + 1) * X) →
          (X : ℝ) ≤ 3 * bias (Ioc s (s + X)) (fun z => a * (z : ZMod Q) ^ 2) H →
          ∀ b : ZMod Q, ∃ z : ℕ, s < z ∧ z ≤ s + X ∧
            H * (a * (z : ZMod Q) ^ 2 - b).valMinAbs.natAbs ≤ Q := by
  obtain ⟨C, hc, hmajor⟩ := quadratic_return_major_arc
  obtain ⟨E, _, hcomp⟩ := complete_budget
  obtain ⟨D, _, hminor⟩ := minor_logs 50
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨max C (max D E), hc.trans (le_max_left _ _), ?_⟩
  filter_upwards [hlog, hmajor, hminor, hcomp] with N hl hma hmi hco P hp Q H X _ hqn hH
    hpq hpx hsq hx
    hx' a ha s hs hs' hb
  have h₁ := (Real.rpow_le_rpow_of_exponent_le hl (le_max_left C (max D E))).trans hp
  have h₂ := (Real.rpow_le_rpow_of_exponent_le hl
    ((le_max_left D E).trans (le_max_right C _))).trans hp
  have hpp : 1 ≤ P := by exact_mod_cast (Real.one_le_rpow hl hc).trans h₁
  have h₂x : 2 * H ≤ X := by
    exact (Nat.mul_le_mul_right H hH).trans ((sq H).ge.trans
      ((Nat.le_mul_of_pos_left _ hpp).trans hpx))
  have hx1 : 0 < X := by omega
  rcases hx.eq_or_lt with he | hxlt
  · subst X
    have he := (Real.rpow_le_rpow_of_exponent_le hl
      ((le_max_right D E).trans (le_max_right C _))).trans hp
    have hq : Q ≤ 2304 * H ^ 3 := (Nat.mul_le_mul_right_iff (NeZero.pos Q)).mp
      (by simpa only [sq] using hx')
    intro b
    by_contra! hmiss
    have h := complete_miss hH hq (h₂x.trans hqn) ha hmiss
    have hpq' : (P : ℝ) * (H : ℝ) ^ 2 ≤ Q := by exact_mod_cast hpq
    exact (mul_lt_mul_of_pos_right (hco.trans_le he)
      (show (0 : ℝ) < (H : ℝ) ^ 2 by positivity)).not_ge
      (hpq'.trans h)
  obtain ⟨A, ha1, ha2, ha3, hk⟩ := min_root (show 0 < 2 * H by omega)
  by_cases hd : ∃ r, nearDen X (2 * H) A (2 * a) r
  · obtain ⟨r, hr⟩ := hd
    exact hma P h₁ Q H X hqn hH hpq hpx hsq hxlt hx' a ha s hs (hs' hxlt) A r ha1 ha2
      (by omega) hk hr
  obtain ⟨hm, hm'⟩ := hmi X A hx1 (hx.trans hqn) ha1 (by omega)
  exfalso
  rcases minor_arc_size (k := 50) s a hx1 hH ha1 ha2 hk hb (not_exists.mp hd) with h | h
  · have hu : (P : ℝ) * H ^ 2 ≤ X := by exact_mod_cast hpx
    have hhp : 0 < (H : ℝ) := by positivity
    have hlt := mul_lt_mul_of_pos_right (hm.trans_le h₂) (sq_pos_of_pos hhp)
    apply hlt.not_ge
    have hr (x y z l : ℝ) : 288 * x * (y * (36 * (2 * x)) * z + 2 * x) * l =
        288 * (y * 72 * z + 2) * l * x ^ 2 := by ring
    exact hu.trans (h.trans_eq (hr _ _ _ _))
  · have hp2 : P ≤ 2304 * H ^ 2 := by
      apply (Nat.mul_le_mul_right_iff (show 0 < H * Q from
        Nat.mul_pos (by omega) (NeZero.pos Q))).mp
      linarith only [hsq, hx']
    have h₃ : (P : ℝ) ≤ 2304 * (H : ℝ) ^ 2 := by exact_mod_cast hp2
    exact (hm'.trans_le h₂).not_ge (h₃.trans (by gcongr))

private lemma quadratic_residue_gaps :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, Real.log N ^ C ≤ P →
      ∀ Q H X : ℕ, 0 < Q → Q ≤ N → 2 ≤ H → P * H ^ 2 ≤ Q →
        P * H ^ 2 ≤ X → P * H * Q ≤ X ^ 2 →
        ∀ a b : ZMod Q, IsUnit a → ∀ s : ℕ, X ≤ s →
          s ≤ (256 * rootFactor N + 1) * X → ∃ z : ℕ, s < z ∧ z ≤ s + X ∧
          H * (a * (z : ZMod Q) ^ 2 - b).valMinAbs.natAbs ≤ Q := by
  obtain ⟨C, hc, hrec⟩ := quadratic_return_high_bias
  refine ⟨C, hc, ?_⟩
  filter_upwards [hrec] with N hn P hp Q H X hQ hN hH hpq hpx hpx' a b ha s hs hs'
  have : NeZero Q := ⟨hQ.ne'⟩
  let Y := min X Q
  have hY : P * H ^ 2 ≤ Y := le_min hpx hpq
  have hY' : P * H * Q ≤ Y ^ 2 := by
    rcases min_choice X Q with h | h
    · exact (show Y = X from h).symm ▸ hpx'
    · change _ ≤ min X Q ^ 2
      rw [h, sq]
      refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left P ?_).trans hpq)
      exact Nat.le_self_pow (by decide) H
  by_contra! hmiss
  have hm (z : ℕ) (hz : z ∈ Ioc s (s + Y)) :
      Q < H * (a * (z : ZMod Q) ^ 2 - b).valMinAbs.natAbs := by
    rw [mem_Ioc] at hz
    exact hmiss z hz.1 (hz.2.trans (Nat.add_le_add_left (min_le_left X Q) _))
  have hbig := large_bias_of_miss (t := fun z => a * (z : ZMod Q) ^ 2 - b)
    (show 0 < H by omega) hm
  rw [bias_sub_const _ (fun z => a * (z : ZMod Q) ^ 2) b, Nat.card_Ioc,
    Nat.add_sub_cancel_left] at hbig
  have hshort := quadratic_short_of_miss (a := a) (b := b) (s := s) ha hH (min_le_right X Q)
    (fun z hz hz' => hm z (mem_Ioc.mpr ⟨hz, hz'⟩))
  obtain ⟨z, hz, hz', hgood⟩ :=
    hn P hp Q H Y hN hH hpq hY hY' (min_le_right X Q) hshort a ha s
      ((min_le_left X Q).trans hs) (by
        intro hlt
        have he : Y = X := by unfold Y at *; omega
        rwa [he]) hbig b
  exact (hmiss z hz (hz'.trans (Nat.add_le_add_left (min_le_left X Q) _))).not_ge hgood

private lemma unscale_residue {q g a H W P X x s : ℕ}
    (hq : 0 < q) (hg : 0 < g) (ha : a.Coprime q) (hP : 1 ≤ P) (hH : 2 ≤ H)
    (hsmall : P * H ^ 2 * g ≤ q) (hW : 2 * q ≤ H * W)
    (hrec : ∀ Q : ℕ, 0 < Q → Q ≤ q → P * H ^ 2 ≤ Q →
      ∀ a b : ZMod Q, IsUnit a → ∃ z : ℕ, s < z ∧ z ≤ s + X ∧
        H * (a * (z : ZMod Q) ^ 2 - b).valMinAbs.natAbs ≤ Q) :
    ∃ z : ℕ, s < z ∧ z ≤ s + X ∧ InStrip q a W x (g * z ^ 2) := by
  let d := g.gcd q
  let Q := q / d
  let u := g / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hq
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hdg : d ∣ g := Nat.gcd_dvd_left _ _
  have heq : d * Q = q := Nat.mul_div_cancel' hdq
  have heu : d * u = g := Nat.mul_div_cancel' hdg
  have hQ : 0 < Q := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have hQq : Q ∣ q := ⟨d, by rw [mul_comm, heq]⟩
  have hQ' : P * H ^ 2 ≤ Q := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hg hdg)).trans hsmall
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero Q := ⟨hQ.ne'⟩
  have haQ := ha.of_dvd_right hQq
  have huQ : u.Coprime Q := Nat.coprime_div_gcd_div_gcd hd
  let A := (u : ZMod Q) * (a : ZMod Q)⁻¹
  have hA : IsUnit A := by
    apply (ZMod.isUnit_iff_coprime u Q).mpr huQ |>.mul
    exact ⟨⟨(a : ZMod Q)⁻¹, a, by rw [mul_comm, ZMod.coe_mul_inv_eq_one _ haQ],
      ZMod.coe_mul_inv_eq_one _ haQ⟩, rfl⟩
  let b := ((x : ZMod q) * (a : ZMod q)⁻¹).val
  have hb : (b : ZMod q) * a = x := by
    unfold b
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (a : ZMod q),
      ZMod.coe_mul_inv_eq_one a ha, mul_one]
  obtain ⟨z, hz, hz', hres⟩ := hrec Q hQ (Nat.le_of_dvd hq hQq) hQ' A (b / d) hA
  let j := (A * (z : ZMod Q) ^ 2 - (b / d : ℕ)).valMinAbs
  have hj : (u : ℤ) * z ^ 2 ≡ (j + (b / d : ℕ)) * a [ZMOD (Q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ Q).mp
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_add, j,
      ZMod.coe_valMinAbs, sub_add_cancel]
    unfold A
    rw [mul_right_comm, mul_assoc (u : ZMod Q), mul_comm _ (a : ZMod Q),
      ZMod.coe_mul_inv_eq_one _ haQ, mul_one]
  have hj' : (d : ℤ) * ((u : ℤ) * z ^ 2) ≡
      (d : ℤ) * ((j + (b / d : ℕ)) * a) [ZMOD (q : ℤ)] := by
    have h := hj.mul_left' (c := (d : ℤ))
    rwa [← Nat.cast_mul, heq] at h
  refine ⟨z, hz, hz', (d : ℤ) * j - (b % d : ℕ), ?_, ?_⟩
  · have hle : H * (d * j.natAbs) ≤ q := by
      rw [mul_left_comm, ← heq]
      exact Nat.mul_le_mul_left d hres
    have hHQ : H ≤ Q := by
      have := Nat.mul_le_mul_right (H ^ 2) hP
      nlinarith
    have hr : H * (b % d) ≤ q := by
      rw [← heq, mul_comm d]
      exact Nat.mul_le_mul hHQ (Nat.mod_lt _ hd).le
    have hsum : d * j.natAbs + b % d ≤ W := by
      apply (Nat.mul_le_mul_left_iff (show 0 < H by omega)).mp
      rw [mul_add]; omega
    apply (Int.natAbs_sub_le _ _).trans
    rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  · apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
    have he := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hj'
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_natCast] at he ⊢
    have hu : (g : ZMod q) = d * (u : ZMod q) := by rw [← Nat.cast_mul, heu]
    have hb' : (d : ZMod q) * (↑(b / d) : ZMod q) + ↑(b % d) = b := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
    rw [Nat.cast_mul, Nat.cast_pow, hu, ← hb, ← hb']
    linear_combination he

private lemma recurrence_budget {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ (C + 1) ≤ k →
      64 ≤ k ∧ ∃ P : ℕ, 1 ≤ P ∧ Real.log N ^ C ≤ P ∧ 1073741824 * P * N ≤ k ^ 3 := by
  have hlog : ∀ᶠ N : ℕ in atTop, 2147483648 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlog, eventually_ge_atTop 1] with N hl hN k hk
  let P := ⌈Real.log N ^ C⌉₊
  have hl' : 1 ≤ Real.log N ^ C := Real.one_le_rpow (by linarith) hc
  have hp : Real.log N ^ C ≤ P := Nat.le_ceil _
  have hp' : 1 ≤ P := by exact_mod_cast hl'.trans hp
  have hroot : 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hlp : 1073741824 * (P : ℝ) ≤ Real.log N ^ (C + 1) := by
    rw [Real.rpow_add (by linarith : 0 < Real.log N), Real.rpow_one]
    have hpc : (P : ℝ) < Real.log N ^ C + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith [mul_le_mul_of_nonneg_left hl (zero_le_one.trans hl')]
  let R := 1073741824 * (P : ℝ)
  have hr : 64 ≤ R := by unfold R; linarith
  have hrk : R * (N : ℝ) ^ (1 / 3 : ℝ) ≤ k := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hlp (by positivity)).trans hk
  refine ⟨?_, P, hp', hp, ?_⟩
  · have h : (64 : ℝ) ≤ k := hr.trans ((le_mul_of_one_le_right (by linarith) hroot).trans hrk)
    exact_mod_cast h
  · have h : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    have hr3 := pow_le_pow_left₀ (by positivity) hrk 3
    rw [mul_pow, h] at hr3
    have hR : R ≤ R ^ 3 := by
      have hr₀ : 0 ≤ R := by linarith
      have hr₂ : 0 ≤ R ^ 2 - 1 := by nlinarith
      nlinarith [mul_nonneg hr₀ hr₂]
    have hb := (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg N : (0 : ℝ) ≤ N)).trans hr3
    unfold R at hb
    exact_mod_cast hb

private lemma strip_frequencies {k q L n m : ℕ} (hk : 64 ≤ k) (hL : 0 < L)
    (hs : k / 32 * L < q) (hv : m * q ≤ 3 * L * n) :
    ∃ H : ℕ, 2 ≤ H ∧ 2 * q ≤ H * (k / 32 * L) ∧ H * k ≤ 256 * q ∧ H * k * m ≤ 768 * n := by
  let W := k / 32 * L
  let H := 2 * (q / W + 1)
  have hw : 0 < W := Nat.mul_pos (by omega) hL
  have hl : 2 * q ≤ H * W := by
    unfold H
    have h := Nat.mod_add_div q W
    have h' := Nat.mod_lt q hw
    rw [mul_assoc, add_mul, one_mul, mul_comm (q / W) W]
    omega
  have hu : H * W ≤ 4 * q := by
    unfold H
    have h := Nat.mul_div_le q W
    rw [mul_assoc, add_mul, one_mul, mul_comm (q / W) W]
    change W < q at hs
    omega
  have hu' : H * k * L ≤ 256 * q := by
    calc H * k * L ≤ H * (64 * (k / 32)) * L := by gcongr; omega
      _ = 64 * (H * W) := by unfold W; ring
      _ ≤ _ := by omega
  refine ⟨H, Nat.le_mul_of_pos_right _ (Nat.succ_pos _), hl,
    (Nat.le_mul_of_pos_right _ hL).trans hu', ?_⟩
  apply (Nat.mul_le_mul_right_iff hL).mp
  linarith only [Nat.mul_le_mul_right m hu', hv]

private lemma quadratic_strip_hit :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C ≤ k →
      ∀ g n m q a L x : ℕ, 0 < g → g * n ≤ N → k ≤ m → m ≤ n →
        0 < q → q ∣ n → a.Coprime q → 0 < L → m * q ≤ 3 * L * n → x ≤ m * n →
        m ≤ k * rootFactor N →
          ∃ z : ℕ, 0 < z ∧ x ≤ g * z ^ 2 ∧ g * z ^ 2 ≤ x + k / 4 * n ∧
            InStrip q a (k / 32 * L) x (g * z ^ 2) := by
  obtain ⟨C, hc, hret⟩ := quadratic_residue_gaps
  refine ⟨C + 1, ?_⟩
  filter_upwards [hret, recurrence_budget hc] with N hrec hN k hk g n m q a L x hg hgn
    hkm hmn hq hqn ha hL hvol hx hmf
  obtain ⟨hk', P, hp, hp', hps⟩ := hN k hk
  have hn : 0 < n := by omega
  have hqN : q ≤ N := (Nat.le_of_dvd hn hqn).trans ((Nat.le_mul_of_pos_left _ hg).trans hgn)
  have hsmall := (Nat.mul_le_mul_left (1073741824 * P) hgn).trans hps
  by_cases hwide : q ≤ k / 32 * L
  · have hbound : 1024 * g * m * 1 ^ 2 ≤ k ^ 2 * n := by
      have h1 : 1073741824 * (g * m) ≤ k ^ 3 := by
        refine (le_trans ?_ hsmall)
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hp) (Nat.mul_le_mul_left _ hmn)
      have h2 := Nat.mul_le_mul_left (k ^ 2) (hkm.trans hmn)
      linarith only [h1, h2, Nat.zero_le (g * m)]
    obtain ⟨s, hs⟩ := root_interval hg hkm hk' hx hbound
    obtain ⟨hz, hz'⟩ := hs (s + 1) (by omega) le_rfl
    exact ⟨s + 1, by omega, hz, hz', full_strip hq ha hwide _ _⟩
  obtain ⟨H, hH, hW, h₁, h₂⟩ := strip_frequencies hk' hL (lt_of_not_ge hwide) hvol
  obtain ⟨hQ, X, hX, hX', hbound⟩ := recurrence_parameters hg hk' hkm hmn hp
    (by omega) hsmall h₁ h₂ (Nat.le_of_dvd hn hqn)
  have hxp : 0 < X := (Nat.mul_pos hp (pow_pos (by omega : 0 < H) 2)).trans_le hX
  obtain ⟨Y, s, hxy, hys, hsy, hs⟩ := root_middle hg hkm hk' hx hmf hxp hbound
  have hhit (Q : ℕ) (hQ₀ : 0 < Q) (hle : Q ≤ q) (hl : P * H ^ 2 ≤ Q)
      (u v : ZMod Q) (hu : IsUnit u) := hrec P hp' Q H Y hQ₀ (hle.trans hqN) hH hl (hX.trans hxy)
        (((Nat.mul_le_mul_left _ hle).trans hX').trans (Nat.pow_le_pow_left hxy 2)) u v hu s hys hsy
  obtain ⟨z, hz, hz', hstrip⟩ := unscale_residue (x := x) hq hg ha hp hH hQ hW hhit
  exact ⟨z, by omega, (hs z hz hz').1, (hs z hz hz').2, hstrip⟩

private lemma exists_square_in_symmetric_sumset :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C ≤ k →
      ∀ B ⊆ Finset.Icc 1 N, k ≤ B.card → B.card ≤ k * rootFactor N → ∀ t ∈ B.subsetSum,
        ∃ u ∈ k • insert 0 B, ∃ v ∈ k • insert 0 B, ∃ z : ℕ, 0 < z ∧ t + u = z ^ 2 + v := by
  obtain ⟨C₁, h₁⟩ := cyclic_strip_cover
  obtain ⟨C₂, h₂⟩ := quadratic_strip_hit
  let C := max 0 (max C₁ C₂)
  refine ⟨C, le_max_left _ _, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [h₁, h₂, hlog, eventually_ge_atTop 1] with N h₁ h₂ hl hN k hk A hA hcard hsize t ht
  have hle (D : ℝ) (hD : D ≤ C) : (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ D ≤ k :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl hD) (by positivity)).trans hk
  have hpos : 0 < k := by
    have hln : 0 < Real.log N := by linarith
    have hnp : 0 < N := hN
    exact_mod_cast (lt_of_lt_of_le (by positivity) hk : (0 : ℝ) < k)
  let g := A.gcd id
  have hd (x : ℕ) (hx : x ∈ A) : g ∣ x := gcd_dvd hx
  obtain ⟨b, hb⟩ := card_pos.mp (hpos.trans_le hcard)
  have hb' : 0 < b := (mem_Icc.mp (hA hb)).1
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (hd b hb) hb'
  let B := A.image fun y => y / g
  have hscale (x : ℕ) (hx : x ∈ B) : g * x ∈ A := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rwa [Nat.mul_div_cancel' (hd y hy)]
  have hc : B.card = A.card := by
    apply card_image_iff.mpr
    intro y hy z hz he
    change y / g = z / g at he
    exact (Nat.mul_div_cancel' (hd y hy)).symm.trans
      ((congrArg (g * ·) he).trans (Nat.mul_div_cancel' (hd z hz)))
  have hprim : B.gcd id = 1 := by
    unfold B
    rw [gcd_image]
    exact gcd_div_id_eq_one hb hb'.ne'
  have hBne : B.Nonempty := card_pos.mp (hc.symm ▸ hpos.trans_le hcard)
  let n := B.max' hBne
  have hn : n ∈ B := max'_mem _ _
  have hB : B ⊆ Icc 1 n := by
    intro y hy
    refine mem_Icc.mpr ⟨?_, le_max' B _ hy⟩
    have := (mem_Icc.mp (hA (hscale _ hy))).1
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at this)
  have hgn := (mem_Icc.mp (hA (hscale _ hn))).2
  have hnN : n ≤ N := (Nat.le_mul_of_pos_left _ hg).trans hgn
  have hm : B.card ≤ n := by simpa using card_le_card hB
  have hkm : k ≤ B.card := hcard.trans_eq hc.symm
  obtain ⟨D, hD, rfl⟩ := mem_subsetSum_iff.mp ht
  obtain ⟨x, hx⟩ := Finset.dvd_sum (s := D) (f := id) (a := g) fun a ha => hd a (hD ha)
  change ∑ a ∈ D, a = g * x at hx
  have hxn : x ≤ B.card * n := by
    apply (Nat.mul_le_mul_left_iff hg).mp
    rw [← hx]
    calc ∑ a ∈ D, a ≤ ∑ _a ∈ D, g * n := sum_le_sum fun a ha => by
            have hmem : a / g ∈ B := mem_image_of_mem _ (hD ha)
            exact (Nat.mul_div_cancel' (hd a (hD ha))).symm.le.trans
              (Nat.mul_le_mul_left g (le_max' B _ hmem))
      _ = D.card * (g * n) := by rw [sum_const, smul_eq_mul]
      _ ≤ B.card * (g * n) := Nat.mul_le_mul_right _ ((card_le_card hD).trans_eq hc.symm)
      _ = g * (B.card * n) := by ring
  obtain ⟨q, a, L, hq, hqn, ha, hL, hvol, hcover⟩ :=
    h₁ k (hle C₁ ((le_max_left _ _).trans (le_max_right _ _))) n hnN B hB hn hprim hkm
  obtain ⟨z, hz, hxz, hzx, hh⟩ := h₂ k (hle C₂ ((le_max_right _ _).trans (le_max_right _ _)))
    g n B.card q a L x hg hgn hkm hm hq hqn ha hL hvol hxn (hc.le.trans hsize)
  obtain ⟨u, hu, v, hv, he⟩ := lift_words (k := k) hB hn (by omega) hxz hzx (hcover _ _ hh)
  refine ⟨g * u, scale_word hscale hu, g * v, scale_word hscale hv, g * z, by positivity, ?_⟩
  rw [hx, ← mul_add, he]
  ring

private lemma card_le_of_symmetric_square {A : Finset ℕ} {k L : ℕ} (hk : 0 < k)
    (hA : A.subsetSum.card ^ 2 < 2 ^ L) (hfree : HasNoSquareSubsetSum A)
    (hsq : ∀ B ⊆ A, k ≤ B.card → B.card ≤ k * (2 + 4 * L ^ 2) → ∀ t ∈ B.subsetSum,
      ∃ u ∈ k • insert 0 B, ∃ v ∈ k • insert 0 B, ∃ z : ℕ, 0 < z ∧ t + u = z ^ 2 + v) :
    A.card ≤ k * (1 + 4 * L ^ 2) := by
  by_contra! hlt
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq (s := A) (Nat.succ_le_iff.mpr hlt)
  have hsmall := (Nat.pow_le_pow_left (card_le_card (subsetSum_mono hE)) 2).trans_lt hA
  obtain ⟨B, hB, hc, t, ht, h⟩ := exists_symmetric_translate hk hsmall
  have hmax : B.card ≤ k * (2 + 4 * L ^ 2) := by
    have := card_le_card hB; nlinarith
  have hsize : k ≤ B.card := by nlinarith
  obtain ⟨u, hu, v, hv, z, hz, he⟩ := hsq B (hB.trans hE) hsize hmax t ht
  obtain ⟨w, hw, hw'⟩ := h u hu v hv
  obtain ⟨D, hD, hsum⟩ := Finset.mem_subsetSum_iff.mp (subsetSum_mono hE hw)
  have heq : ∑ a ∈ D, a = z ^ 2 := hsum.trans (Nat.add_right_cancel (hw'.symm.trans he))
  have hne : D.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    rw [sum_empty] at heq
    exact (pow_ne_zero 2 hz.ne') heq.symm
  exact hfree D hD hne ⟨z, by rw [heq, sq]⟩

private lemma card_subsetSum_sq_lt {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) : A.subsetSum.card ^ 2 < 2 ^ (6 * (Nat.log 2 N + 1)) := by
  have hc : A.card ≤ N := by simpa using card_le_card hA
  have hsub : A.subsetSum ⊆ Finset.range (N * N + 1) := by
    intro x hx
    obtain ⟨D, hD, rfl⟩ := mem_subsetSum_iff.mp hx
    rw [mem_range, Nat.lt_succ_iff]
    have hd := sum_le_card_nsmul D id N fun a ha => (mem_Icc.mp (hA (hD ha))).2
    rw [smul_eq_mul] at hd
    exact hd.trans (Nat.mul_le_mul_right _ ((card_le_card hD).trans hc))
  have hcard : A.subsetSum.card ≤ N ^ 3 := by
    have h := card_le_card hsub
    rw [card_range] at h
    nlinarith [Nat.mul_le_mul_right (N * N) hN]
  have hexp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  calc A.subsetSum.card ^ 2 ≤ (N ^ 3) ^ 2 := Nat.pow_le_pow_left hcard 2
    _ = N ^ 6 := by ring
    _ < (2 ^ (Nat.log 2 N + 1)) ^ 6 := Nat.pow_lt_pow_left hexp (by decide)
    _ = _ := by rw [← pow_mul, Nat.mul_comm _ 6]

/-- The upper bound of Erdős Problem 587 for each set, with a constant: there are reals `K` and
`C` such that for all large `N`, every `A ⊆ {1, …, N}` with no nonempty subset summing to a
perfect square has at most `K N^{1/3} (log N)^C` elements. -/
theorem exists_card_le_mul_of_hasNoSquareSubsetSum :
    ∃ K C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N, HasNoSquareSubsetSum A →
      (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C := by
  obtain ⟨C, hC, hsq⟩ := exists_square_in_symmetric_sumset
  obtain ⟨K, hK⟩ := log_budget hC
  refine ⟨K, C + 2, ?_⟩
  filter_upwards [hsq, hK, eventually_ge_atTop 2] with N hN hlog h2 A hA hfree
  obtain ⟨k, hk, hk', hb⟩ := hlog
  refine le_trans ?_ hb
  exact Nat.cast_le.mpr (card_le_of_symmetric_square hk (card_subsetSum_sq_lt h2 hA) hfree
    (fun B hB => hN k hk' B (hB.trans hA)))

/-- The upper bound of Erdős Problem 587 for each set: there is a real `C` such that for all
large `N`, every `A ⊆ {1, …, N}` with no nonempty subset summing to a perfect square has at most
`N^{1/3} (log N)^C` elements. -/
theorem card_le_of_hasNoSquareSubsetSum :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N, HasNoSquareSubsetSum A →
      (A.card : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C := by
  obtain ⟨K, C, h⟩ := exists_card_le_mul_of_hasNoSquareSubsetSum
  refine ⟨C + 1, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, max K 1 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h, hlog] with N hN hNlog A hA hfree
  have hl0 : 0 < Real.log N := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hNlog)
  have hx : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg hl0.le _)
  calc (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C := hN A hA hfree
    _ = K * ((N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C) := by ring
    _ ≤ Real.log N * ((N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) hNlog) hx
    _ = (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ (C + 1) := by
        rw [Real.rpow_add hl0, Real.rpow_one]
        ring

/-- The upper bound of Erdős Problem 587: there is a real `C` such that for all large `N`,
`maxNoSquareSubsetSum N ≤ N^{1/3} (log N)^C`. -/
theorem exists_eventually_maxNoSquareSubsetSum_le :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (maxNoSquareSubsetSum N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * Real.log N ^ C := by
  obtain ⟨C, hC⟩ := card_le_of_hasNoSquareSubsetSum
  refine ⟨C, hC.mono fun N hN => ?_⟩
  obtain ⟨A, hA, hfree, hcard⟩ := exists_card_eq_maxNoSquareSubsetSum N
  rw [← hcard]
  exact hN A hA hfree

/--
Resolved true: Erdős observed that `|A| ≫ N^{1/3}` is possible (the first `≈ N^{1/3}` multiples of a
prime `p ≈ N^{2/3}`), and Nguyen and Vu proved `|A| ≤ N^{1/3} (log N)^C` for large `N`;
erdosproblems.com/587 lists the problem as solved. Source: T. F. Bloom, Erdős Problems, Problem
#587, https://www.erdosproblems.com/587 (status SOLVED); resolution: H. H. Nguyen and V. H. Vu,
Squares in sumsets, in An Irregular Mind (2010), 491-524, arXiv:0811.1311, abstract: the maximum
cardinality is of order n^{1/3+o(1)}; inequality (7): SF(n) ≤ n^{1/3} (log n)^C; lower bound N^{1/3}
≪ |A| by Erdős' construction (erdosproblems.com/587, 'essentially solved'),
https://arxiv.org/abs/0811.1311.
-/
public theorem maxNoSquareSubsetSumOrder_holds : maxNoSquareSubsetSumOrder := by
  obtain ⟨C, hC⟩ := exists_eventually_maxNoSquareSubsetSum_le
  exact ⟨1 / 4, by norm_num, C, eventually_le_maxNoSquareSubsetSum.and hC⟩

end MathlibExt.NumberTheory.NoSquareSubsetSumErdosProblem587Wanted
