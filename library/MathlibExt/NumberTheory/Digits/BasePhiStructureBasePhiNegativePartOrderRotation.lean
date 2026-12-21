/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Destutter
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.NumberTheory.Digits.BasePhiLucasFib
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsComplete
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.Digits.BasePhiLucasSplitting
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNoEndBlockOneZerosOne
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructure
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiLucasBorderCodes
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNoBlockOneZerosDot
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureLucasIntervals
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiPropagationPrinciple
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Digits.BasePhiConjugate
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers
import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsBergmanLowestPositionLucasInterval

/-!
# The codes of the negative parts follow the golden rotation

For `n ≥ 1`, the codes `c(N) = ∑_{i ∈ β⁻(N)} F_{i+2n}` of the negative parts of the base phi
expansions of `N = L_{2n-1} + 1, …, L_{2n+1}`, with runs of equal values merged, form a
permutation of `0, …, F_{2n} - 1` along which `{(k+1)φ}` strictly decreases
(`basePhi_negative_part_order_rotation`).

The proof does not follow the paper's recursion. Write `b(N) = ∑_{i ∈ β⁺(N)} F_i` for the Fibonacci
weight of the positive part. Then:

* `b` is weakly increasing with steps at most one. With `P` the value of the positive part, `x`
  that of the negative part and `P'` the conjugate of `P`, one has `P + x = N`,
  `b √5 = P - P'`, `0 ≤ x < 1`, `-1 < P' < φ`, and `P' < φ - 1` once `x ≥ φ - 1`.
* `∑_{i ∈ S} F_{i+2n} = N F_{2n}` by conjugation; with `F_{i+2n} = F_i F_{2n-1} + F_{i+1} F_{2n}`
  and Cassini's identity this gives `F_{2n} ∣ c(N) F_{2n-1} + b(N)`.
* Hence `F_{2n} {(c(N)+1)φ} = F_{2n+1} - b(N) - ε` with `0 < ε < 1`, so the fractional parts
  decrease as `b` increases, and equal `b` give equal codes.
* `b` runs from `F_{2n-1}` to `F_{2n+1} - 1` over the interval, which gives every code.

Existence of base phi expansions is proved by adding one to an expansion and normalising.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Theorem 12.
-/

open scoped goldenRatio

namespace MetaMathlibExt

@[expose] public section

namespace basePhi_negative_part_order_rotation

open BasePhiRepresentations (pow_add_prev bergman_value_lt)

/-! ### Existence of base phi expansions -/

-- Collapsing the digits `011` to `100` keeps the value.
private theorem carry {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) (hp : i - 1 ∈ S) (hn : i + 1 ∉ S) :
    basePhiValue (insert (i + 1) ((S.erase i).erase (i - 1))) = basePhiValue S := by
  have hp' : i - 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega, hp⟩
  have h₁ : basePhiValue S = φ ^ i + basePhiValue (S.erase i) :=
    (Finset.add_sum_erase S (fun j => φ ^ j) hi).symm
  have h₂ : basePhiValue (S.erase i) =
      φ ^ (i - 1) + basePhiValue ((S.erase i).erase (i - 1)) :=
    (Finset.add_sum_erase (S.erase i) (fun j => φ ^ j) hp').symm
  rw [basePhiValue_eq_sum, Finset.sum_insert
    (fun h => hn (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))), ← basePhiValue_eq_sum]
  linarith [pow_add_prev i]

-- Every finite set of positions has a Bergman expansion of the same value.
private theorem exists_bergman (S : Finset ℤ) :
    ∃ T, IsBergmanExpansion T ∧ basePhiValue T = basePhiValue S := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hB : IsBergmanExpansion S
    · exact ⟨S, hB, rfl⟩
    · let A := S.filter (fun i => i - 1 ∈ S)
      have hA : A.Nonempty := by
        unfold IsBergmanExpansion at hB
        push Not at hB
        obtain ⟨i, hi, hj⟩ := hB
        exact ⟨i + 1, Finset.mem_filter.mpr ⟨hj, by simpa using hi⟩⟩
      let i := A.max' hA
      obtain ⟨hi, hp⟩ : i ∈ S ∧ i - 1 ∈ S :=
        Finset.mem_filter.mp (Finset.max'_mem _ _)
      have hn : i + 1 ∉ S := by
        intro hh
        have hle := Finset.le_max' A (i + 1)
          (Finset.mem_filter.mpr ⟨hh, by simpa using hi⟩)
        change i + 1 ≤ i at hle
        omega
      have hfresh : i + 1 ∉ (S.erase i).erase (i - 1) :=
        fun h => hn (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hp' : i - 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega, hp⟩
      have hu : (insert (i + 1) ((S.erase i).erase (i - 1))).card < n := by
        have h₁ := Finset.card_erase_add_one hi
        have h₂ := Finset.card_erase_add_one hp'
        rw [Finset.card_insert_of_notMem hfresh]
        omega
      obtain ⟨T, hT, hval⟩ := ih _ hu _ rfl
      exact ⟨T, hT, hval.trans (carry hi hp hn)⟩

-- `1 + ∑_{j<k} φ ^ (-2j) = ∑_{j<k} φ ^ (1-2j) + φ ^ (-2k)`.
private theorem sum_shift (k : ℕ) :
    ∑ j ∈ Finset.range k, φ ^ (-(2 * (j : ℤ)) + 1) + φ ^ (-(2 * (k : ℤ))) =
      ∑ j ∈ Finset.range k, φ ^ (-(2 * (j : ℤ))) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h₁ := pow_add_prev (-(2 * (k : ℤ)))
    have h₂ := pow_add_prev (-(2 * (k : ℤ)) - 1)
    rw [show -(2 * (k : ℤ)) - 1 - 1 = -(2 * ((k + 1 : ℕ) : ℤ)) by push_cast; ring,
      show -(2 * (k : ℤ)) - 1 + 1 = -(2 * (k : ℤ)) by ring] at h₂
    linarith

-- Adding one to a Bergman expansion: the digits `1` at `0, -2, …, -2(k-1)` move up by one and
-- a digit `1` is put at the first free even position `-2k`.
private theorem exists_add_one {S : Finset ℤ} (hS : IsBergmanExpansion S) :
    ∃ T : Finset ℤ, basePhiValue T = basePhiValue S + 1 := by
  classical
  have hex : ∃ k : ℕ, -(2 * (k : ℤ)) ∉ S := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun k : ℕ => -(2 * (k : ℤ))) := by
      intro a b hab
      simp only at hab
      omega
    exact (Set.infinite_of_injective_forall_mem hinj (fun k => Finset.mem_coe.mpr (h k)))
      S.finite_toSet
  have hkS : -(2 * (Nat.find hex : ℤ)) ∉ S := Nat.find_spec hex
  have hE : ∀ j < Nat.find hex, -(2 * (j : ℤ)) ∈ S := fun j hj =>
    not_not.mp (Nat.find_min hex hj)
  set k := Nat.find hex
  let E := (Finset.range k).image (fun j : ℕ => -(2 * (j : ℤ)))
  let E₁ := (Finset.range k).image (fun j : ℕ => -(2 * (j : ℤ)) + 1)
  have hES : E ⊆ S := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hE j (Finset.mem_range.mp hj)
  refine ⟨insert (-(2 * (k : ℤ))) ((S \ E) ∪ E₁), ?_⟩
  have hd : Disjoint (S \ E) E₁ := by
    rw [Finset.disjoint_left]
    intro i hi hi₁
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi₁
    exact hS _ (hE j (Finset.mem_range.mp hj)) (Finset.mem_sdiff.mp hi).1
  have hnot : -(2 * (k : ℤ)) ∉ (S \ E) ∪ E₁ := by
    rw [Finset.mem_union, not_or]
    refine ⟨fun h => hkS (Finset.mem_sdiff.mp h).1, fun h => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    omega
  have hsplit : ∑ i ∈ S \ E, φ ^ i + ∑ i ∈ E, φ ^ i = ∑ i ∈ S, φ ^ i :=
    Finset.sum_sdiff hES
  have hEv : ∑ i ∈ E, φ ^ i = ∑ j ∈ Finset.range k, φ ^ (-(2 * (j : ℤ))) :=
    Finset.sum_image (fun a _ b _ h => by omega)
  have hE₁ : ∑ i ∈ E₁, φ ^ i = ∑ j ∈ Finset.range k, φ ^ (-(2 * (j : ℤ)) + 1) :=
    Finset.sum_image (fun a _ b _ h => by omega)
  rw [basePhiValue_eq_sum, basePhiValue_eq_sum, Finset.sum_insert hnot, Finset.sum_union hd]
  linarith [sum_shift k]

-- Every natural number has a base phi expansion.
private theorem exists_expansion (N : ℕ) : ∃ S, IsBasePhiExpansion N S := by
  induction N with
  | zero => exact ⟨∅, isBasePhiExpansion_zero⟩
  | succ N ih =>
    obtain ⟨S, hS, hv⟩ := ih
    obtain ⟨T, hT⟩ := exists_add_one hS
    obtain ⟨U, hU, hUv⟩ := exists_bergman T
    exact ⟨U, hU, by rw [hUv, hT, hv]; push_cast; ring⟩

/-! ### The positive and negative parts -/

-- The value of the negative part.
private noncomputable def negVal (S : Finset ℤ) : ℝ := ∑ i ∈ S.filter (· < 0), φ ^ i

-- The value of the positive part.
private noncomputable def posVal (S : Finset ℤ) : ℝ := ∑ i ∈ S.filter (0 ≤ ·), φ ^ i

-- The conjugate of the value of the positive part.
private noncomputable def conjVal (S : Finset ℤ) : ℝ := ∑ i ∈ S.filter (0 ≤ ·), ψ ^ i

-- The Fibonacci weight of the positive part.
private def bval (S : Finset ℤ) : ℕ := ∑ i ∈ S.filter (0 ≤ ·), Nat.fib i.toNat

-- The code of the negative part.
private def code (n : ℕ) (S : Finset ℤ) : ℕ := ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * n).toNat

private theorem filter_not_nonneg (S : Finset ℤ) :
    S.filter (fun i => ¬ 0 ≤ i) = S.filter (· < 0) :=
  Finset.filter_congr (fun _ _ => not_le)

private theorem bergman_filter {S : Finset ℤ} (hS : IsBergmanExpansion S) (p : ℤ → Prop)
    [DecidablePred p] : IsBergmanExpansion (S.filter p) :=
  fun i hi hj => hS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1

-- `φ ^ (-1) = φ - 1`.
private theorem zpow_neg_one_eq : φ ^ (-1 : ℤ) = φ - 1 := by
  rw [zpow_neg_one, Real.inv_goldenRatio, ← Real.one_sub_goldenRatio]
  ring

-- Splitting a conjugate sum into the even and the odd positions.
private theorem conj_split (T : Finset ℤ) :
    ∑ i ∈ T, ψ ^ i = basePhiValue ((T.filter (fun i => i % 2 = 0)).image (fun i => -i)) -
      basePhiValue ((T.filter (fun i => ¬ i % 2 = 0)).image (fun i => -i)) := by
  have hψ : ψ = -φ⁻¹ := by
    rw [Real.inv_goldenRatio]
    ring
  rw [← Finset.sum_filter_add_sum_filter_not T (fun i => i % 2 = 0), basePhiValue_eq_sum,
    basePhiValue_eq_sum, Finset.sum_image (fun a _ b _ h => by omega),
    Finset.sum_image (fun a _ b _ h => by omega), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact BasePhiConjugate.even_pow_eq (Int.even_iff.mpr (Finset.mem_filter.mp hi).2)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hodd : Odd i := Int.odd_iff.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
    rw [hψ, hodd.neg_zpow (φ⁻¹), inv_zpow, ← zpow_neg]

-- For nonnegative positions the conjugate sum lies in `(-1, φ)`, and below `φ - 1` without `0`.
private theorem conj_bounds (T : Finset ℤ) (hT : ∀ i ∈ T, 0 ≤ i) :
    -1 < ∑ i ∈ T, ψ ^ i ∧ ∑ i ∈ T, ψ ^ i < φ ∧ ((0 : ℤ) ∉ T → ∑ i ∈ T, ψ ^ i < φ - 1) := by
  rw [conj_split]
  set E := (T.filter (fun i => i % 2 = 0)).image (fun i => -i) with hEdef
  set O := (T.filter (fun i => ¬ i % 2 = 0)).image (fun i => -i) with hOdef
  have hEb : IsBergmanExpansion E := by
    intro i hi hj
    rw [hEdef, Finset.mem_image] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, hb'⟩ := hj
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hOb : IsBergmanExpansion O := by
    intro i hi hj
    rw [hOdef, Finset.mem_image] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, hb'⟩ := hj
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hE0 : 0 ≤ basePhiValue E :=
    Finset.sum_nonneg fun _ _ => (zpow_pos Real.goldenRatio_pos _).le
  have hO0 : 0 ≤ basePhiValue O :=
    Finset.sum_nonneg fun _ _ => (zpow_pos Real.goldenRatio_pos _).le
  have hE1 : basePhiValue E < φ := by
    have := bergman_value_lt hEb (k := 1) (by
      intro i hi
      rw [hEdef, Finset.mem_image] at hi
      obtain ⟨a, ha, rfl⟩ := hi
      have := hT a (Finset.mem_filter.mp ha).1
      omega)
    rwa [zpow_one] at this
  have hO1 : basePhiValue O < 1 := by
    have := bergman_value_lt hOb (k := 0) (by
      intro i hi
      rw [hOdef, Finset.mem_image] at hi
      obtain ⟨a, ha, rfl⟩ := hi
      have h1 := hT a (Finset.mem_filter.mp ha).1
      have h2 := (Finset.mem_filter.mp ha).2
      omega)
    rwa [zpow_zero] at this
  refine ⟨by linarith, by linarith, fun h0 => ?_⟩
  have := bergman_value_lt hEb (k := -1) (by
    intro i hi
    rw [hEdef, Finset.mem_image] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    have h1 := hT a (Finset.mem_filter.mp ha).1
    have h2 := (Finset.mem_filter.mp ha).2
    have h3 : a ≠ 0 := fun h => h0 (h ▸ (Finset.mem_filter.mp ha).1)
    omega)
  rw [zpow_neg_one_eq] at this
  linarith

-- The real-number facts about the two parts of a base phi expansion.
private theorem parts {N : ℕ} {S : Finset ℤ} (h : IsBasePhiExpansion N S) :
    posVal S + negVal S = N ∧ 0 ≤ negVal S ∧ negVal S < 1 ∧ -1 < conjVal S ∧ conjVal S < φ ∧
      (φ - 1 ≤ negVal S → conjVal S < φ - 1) ∧ (bval S : ℝ) * √5 = posVal S - conjVal S := by
  have hT : ∀ i ∈ S.filter (0 ≤ ·), 0 ≤ i := fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨hc1, hc2, hc3⟩ := conj_bounds _ hT
  refine ⟨?_, Finset.sum_nonneg fun _ _ => (zpow_pos Real.goldenRatio_pos _).le, ?_, hc1, hc2,
    ?_, ?_⟩
  · rw [posVal, negVal, ← filter_not_nonneg, Finset.sum_filter_add_sum_filter_not, ← h.2,
      basePhiValue_eq_sum]
  · have := bergman_value_lt (bergman_filter h.1 (· < 0)) (k := 0)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    rwa [zpow_zero] at this
  · intro hx
    have hm : (-1 : ℤ) ∈ S := by
      by_contra hm
      have := bergman_value_lt (bergman_filter h.1 (· < 0)) (k := -1) (by
        intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 : i ≠ -1 := fun e => hm (e ▸ (Finset.mem_filter.mp hi).1)
        omega)
      rw [zpow_neg_one_eq] at this
      exact absurd hx (not_le.mpr this)
    have h0 : (0 : ℤ) ∉ S := by simpa using h.1 (-1) hm
    exact hc3 fun h' => h0 (Finset.mem_filter.mp h').1
  · have h5 : (0 : ℝ) < √5 := by positivity
    rw [bval, posVal, conjVal, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 := hT i hi
    have e1 : φ ^ i = φ ^ i.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hi0]
    have e2 : ψ ^ i = ψ ^ i.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hi0]
    rw [Real.coe_fib_eq, e1, e2]
    field_simp

/-! ### Monotonicity of the Fibonacci weight of the positive part -/

private theorem sqrt_five_eq : √5 = 2 * φ - 1 := by
  linarith [Real.goldenRatio_sub_goldenConj, Real.goldenRatio_add_goldenConj]

-- The weight `b` of the positive part does not decrease.
private theorem bval_mono {N N' : ℕ} {S S' : Finset ℤ} (h : IsBasePhiExpansion N S)
    (h' : IsBasePhiExpansion N' S') (hNN : N < N') : bval S ≤ bval S' := by
  obtain ⟨e1, n0, n1, c0, c1, c2, eb⟩ := parts h
  obtain ⟨e1', n0', n1', c0', c1', c2', eb'⟩ := parts h'
  by_contra hlt
  push Not at hlt
  have hb : (bval S' : ℝ) + 1 ≤ bval S := by exact_mod_cast hlt
  have hN : (N : ℝ) + 1 ≤ N' := by exact_mod_cast hNN
  have hm : 0 ≤ ((bval S : ℝ) - bval S' - 1) * √5 :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg 5)
  have h5 := sqrt_five_eq
  have hφ := Real.one_lt_goldenRatio
  by_cases hx : φ - 1 ≤ negVal S'
  · have := c2' hx
    linarith
  · push Not at hx
    linarith

-- The weight `b` of the positive part grows by at most one from `N` to `N + 1`.
private theorem bval_step {N : ℕ} {S S' : Finset ℤ} (h : IsBasePhiExpansion N S)
    (h' : IsBasePhiExpansion (N + 1) S') : bval S' ≤ bval S + 1 := by
  obtain ⟨e1, n0, n1, c0, c1, c2, eb⟩ := parts h
  obtain ⟨e1', n0', n1', c0', c1', c2', eb'⟩ := parts h'
  by_contra hlt
  push Not at hlt
  have hb : (bval S : ℝ) + 2 ≤ bval S' := by exact_mod_cast hlt
  have hm : 0 ≤ ((bval S' : ℝ) - bval S - 2) * √5 :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg 5)
  have h5 := sqrt_five_eq
  have h2 : (2 : ℝ) < √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  push_cast at e1'
  by_cases hx : φ - 1 ≤ negVal S
  · have := c2 hx
    linarith only [eb, eb', e1, e1', hm, h5, h2, n1, n0', c0', this]
  · push Not at hx
    linarith only [eb, eb', e1, e1', hm, h5, h2, hx, n0', c0', c1]

/-! ### Fibonacci identities -/

-- Cassini's identity.
private theorem cassini (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) ^ 2 - Nat.fib m * Nat.fib (m + 2) = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : (Nat.fib (m + 2) : ℤ) = Nat.fib m + Nat.fib (m + 1) := by
      exact_mod_cast Nat.fib_add_two
    have h3 : (Nat.fib (m + 3) : ℤ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
      exact_mod_cast Nat.fib_add_two
    rw [pow_succ]
    linear_combination (-(Nat.fib (m + 1) : ℤ)) * h3 + (Nat.fib (m + 2) : ℤ) * h2 - ih

-- `1 + ∑_{i<n} F_{2i+2} = F_{2n+1}`.
private theorem sum_fib_even (n : ℕ) :
    ∑ i ∈ Finset.range n, Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf := Nat.fib_add_two (n := 2 * n + 1)
    rw [Finset.sum_range_succ, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, hf,
      show 2 * n + 1 + 1 = 2 * n + 2 by ring]
    omega

-- A Bergman sum of Fibonacci numbers with indices in `[2, m + 2)` is below `F_{m+2}`.
private theorem fib_sum_lt (a : ℤ) (m : ℕ) : ∀ U : Finset ℤ, IsBergmanExpansion U →
    (∀ i ∈ U, a + 2 ≤ i ∧ i < a + m + 2) →
      ∑ i ∈ U, Nat.fib (i - a).toNat < Nat.fib (m + 2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U hU hb
    rcases m with _ | m
    · have : U = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        have := hb i hi
        omega
      simp [this]
    · by_cases htop : a + m + 2 ∈ U
      · have hnot : a + m + 1 ∉ U := fun h => hU _ h (by
          rwa [show a + m + 1 + 1 = a + m + 2 by ring])
        have hsplit := Finset.add_sum_erase U (fun i => Nat.fib (i - a).toNat) htop
        have hval : (a + m + 2 - a).toNat = m + 2 := by omega
        rw [← hsplit, hval]
        have hrest : ∀ i ∈ U.erase (a + m + 2), a + 2 ≤ i ∧ i < a + m + 1 := by
          intro i hi
          have h1 := hb i (Finset.mem_of_mem_erase hi)
          have h2 := Finset.ne_of_mem_erase hi
          have h3 : i ≠ a + m + 1 := fun e => hnot (e ▸ Finset.mem_of_mem_erase hi)
          push_cast at h1
          omega
        have hf : Nat.fib (m + 1 + 2) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
        rcases m with _ | m
        · have : U.erase (a + ((0 : ℕ) : ℤ) + 2) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun i hi => by
              have := hrest i hi
              omega
          rw [this, Finset.sum_empty]
          decide
        · have := ih m (by omega) (U.erase _)
            (fun i hi hj => hU i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj))
            (fun i hi => by have := hrest i hi; push_cast at this ⊢; omega)
          have e2 : Nat.fib (m + 1 + 1) = Nat.fib (m + 2) := rfl
          omega
      · have := ih m (by omega) U hU (fun i hi => by
          have h1 := hb i hi
          have h2 : i ≠ a + m + 2 := fun e => htop (e ▸ hi)
          push_cast at h1
          omega)
        have hmono := Nat.fib_mono (show m + 2 ≤ m + 1 + 2 by omega)
        omega

/-! ### The code of the negative part -/

-- On `Ξ_n` the lowest digit `1` is at position `-2n`.
private theorem lowest (n : ℕ) (hn : 1 ≤ n) {N : ℕ} (hN1 : lucasNumber (2 * n - 1) + 1 ≤ N)
    (hN2 : N ≤ lucasNumber (2 * n + 1)) {S : Finset ℤ} (h : IsBasePhiExpansion N S) :
    -(2 * (n : ℤ)) ∈ S ∧ ∀ i ∈ S, -(2 * (n : ℤ)) ≤ i := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have h0 := h.2
      rw [basePhiValue_empty] at h0
      have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    · exact hne
  have hR := Finset.isLeast_min' S hne
  have hlow : -(S.min' hne) = 2 * (n : ℤ) := by
    by_cases hlt : N + 1 ≤ lucasNumber (2 * n)
    · have := (bergman_lowest_position_lucasInterval N (n - 1) h.1 h.2 hR).2 (by
        rw [Set.mem_Icc, show 2 * (n - 1) + 1 = 2 * n - 1 by omega,
          show 2 * (n - 1) + 2 = 2 * n by omega]
        omega)
      omega
    · exact (bergman_lowest_position_lucasInterval N n h.1 h.2 hR).1 ⟨by omega, hN2⟩
  refine ⟨?_, fun i hi => ?_⟩
  · have := Finset.min'_mem S hne
    rwa [show S.min' hne = -(2 * (n : ℤ)) by omega] at this
  · have := Finset.min'_le S i hi
    omega

-- The code is below `F_{2n}`.
private theorem code_lt (n : ℕ) (hn : 1 ≤ n) {S : Finset ℤ} (hS : IsBergmanExpansion S)
    (hmem : -(2 * (n : ℤ)) ∈ S) (hlow : ∀ i ∈ S, -(2 * (n : ℤ)) ≤ i) :
    code n S < Nat.fib (2 * n) := by
  have hnot : -(2 * (n : ℤ)) + 1 ∉ S := hS _ hmem
  have hsub : S.filter (fun i => -(2 * (n : ℤ)) + 2 ≤ i ∧ i < 0) ⊆ S.filter (· < 0) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.2⟩
  have heq := Finset.sum_subset hsub
      (f := fun i : ℤ => Nat.fib (i + 2 * n).toNat) (by
    intro i hi hni
    rw [Finset.mem_filter] at hi hni
    have h1 := hlow i hi.1
    have h2 : i ≠ -(2 * (n : ℤ)) + 1 := fun e => hnot (e ▸ hi.1)
    have h3 : i = -(2 * (n : ℤ)) := by
      by_contra h3
      exact hni ⟨hi.1, by omega, hi.2⟩
    simp [h3])
  rw [code, ← heq]
  have := fib_sum_lt (-(2 * (n : ℤ))) (2 * n - 2) _
      (bergman_filter hS (fun i => -(2 * (n : ℤ)) + 2 ≤ i ∧ i < 0)) (by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    omega)
  rw [show 2 * n - 2 + 2 = 2 * n by omega] at this
  calc _ = ∑ i ∈ S.filter (fun i => -(2 * (n : ℤ)) + 2 ≤ i ∧ i < 0),
        Nat.fib (i - -(2 * (n : ℤ))).toNat :=
          Finset.sum_congr rfl fun i _ => by rw [sub_neg_eq_add]
    _ < _ := this

-- `∑_{i ∈ S} F_{i+2n} = N F_{2n}`, split into the code and the positive part.
private theorem code_add (n : ℕ) (hn : 1 ≤ n) {N : ℕ} {S : Finset ℤ}
    (h : IsBasePhiExpansion N S) (hlow : ∀ i ∈ S, -(2 * (n : ℤ)) ≤ i) :
    ∃ A : ℕ, code n S + bval S * Nat.fib (2 * n - 1) + A * Nat.fib (2 * n) =
      N * Nat.fib (2 * n) := by
  have hψ := BasePhiConjugate.conj_sum_eq h.2
  have hφ := h.2
  rw [basePhiValue_eq_sum] at hφ
  have h5 : (0 : ℝ) < √5 := by positivity
  have key : ∀ i ∈ S, (Nat.fib (i + 2 * n).toNat : ℝ) * √5 =
      φ ^ (2 * n) * φ ^ i - ψ ^ (2 * n) * ψ ^ i := by
    intro i hi
    have hnn : 0 ≤ i + 2 * (n : ℤ) := by linarith [hlow i hi]
    have e : ∀ x : ℝ, x ≠ 0 → x ^ (i + 2 * (n : ℤ)).toNat = x ^ (2 * n) * x ^ i := by
      intro x hx
      calc x ^ (i + 2 * (n : ℤ)).toNat = x ^ (((i + 2 * (n : ℤ)).toNat : ℕ) : ℤ) :=
            (zpow_natCast x _).symm
        _ = x ^ (i + ((2 * n : ℕ) : ℤ)) := by
            rw [Int.toNat_of_nonneg hnn, Nat.cast_mul, Nat.cast_ofNat]
        _ = x ^ (2 * n) * x ^ i := by rw [zpow_add₀ hx, zpow_natCast, mul_comm]
    rw [Real.coe_fib_eq, e φ Real.goldenRatio_ne_zero, e ψ Real.goldenConj_ne_zero]
    field_simp
  have hsum : ∑ i ∈ S, Nat.fib (i + 2 * n).toNat = N * Nat.fib (2 * n) := by
    have : (∑ i ∈ S, (Nat.fib (i + 2 * n).toNat : ℝ)) * √5 =
        ((N : ℝ) * Nat.fib (2 * n)) * √5 := by
      rw [Finset.sum_mul, Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hψ, hφ, Real.coe_fib_eq]
      field_simp
    exact_mod_cast mul_right_cancel₀ h5.ne' this
  refine ⟨∑ i ∈ S.filter (0 ≤ ·), Nat.fib (i.toNat + 1), ?_⟩
  have hpos : ∑ i ∈ S.filter (0 ≤ ·), Nat.fib (i + 2 * n).toNat = bval S * Nat.fib (2 * n - 1) +
      (∑ i ∈ S.filter (0 ≤ ·), Nat.fib (i.toNat + 1)) * Nat.fib (2 * n) := by
    rw [bval, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 := (Finset.mem_filter.mp hi).2
    rw [show (i + 2 * (n : ℤ)).toNat = i.toNat + (2 * n - 1) + 1 by omega, Nat.fib_add,
      show 2 * n - 1 + 1 = 2 * n by omega]
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not S (0 ≤ ·), filter_not_nonneg, hpos, code]
  ring

-- The divisibility `F_{2n} ∣ c F_{2n-1} + b`.
private theorem fib_dvd (n : ℕ) (hn : 1 ≤ n) {N : ℕ} {S : Finset ℤ}
    (h : IsBasePhiExpansion N S) (hlow : ∀ i ∈ S, -(2 * (n : ℤ)) ≤ i) :
    (Nat.fib (2 * n) : ℤ) ∣ code n S * Nat.fib (2 * n - 1) + bval S := by
  obtain ⟨A, hA⟩ := code_add n hn h hlow
  have hA' : (code n S : ℤ) + bval S * Nat.fib (2 * n - 1) + A * Nat.fib (2 * n) =
      N * Nat.fib (2 * n) := by exact_mod_cast hA
  have hc := cassini (2 * n - 2)
  rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show 2 * n - 2 + 2 = 2 * n by omega,
    show 2 * n - 2 = 2 * (n - 1) by omega, pow_mul] at hc
  norm_num at hc
  refine ⟨Nat.fib (2 * n - 1) * ((N : ℤ) - A) - bval S * Nat.fib (2 * (n - 1)), ?_⟩
  linear_combination (Nat.fib (2 * n - 1) : ℤ) * hA' - (bval S : ℤ) * hc

-- The fractional part of `(c + 1) φ` in terms of `b`.
private theorem fract_bounds (n : ℕ) (hn : 1 ≤ n) {c b : ℕ} (hc : c < Nat.fib (2 * n))
    (hdvd : (Nat.fib (2 * n) : ℤ) ∣ c * Nat.fib (2 * n - 1) + b)
    (hb1 : Nat.fib (2 * n - 1) ≤ b) (hb2 : b + 1 ≤ Nat.fib (2 * n + 1)) :
    (Nat.fib (2 * n + 1) : ℝ) - b - 1 < Int.fract (((c : ℝ) + 1) * φ) * Nat.fib (2 * n) ∧
      Int.fract (((c : ℝ) + 1) * φ) * Nat.fib (2 * n) < (Nat.fib (2 * n + 1) : ℝ) - b := by
  obtain ⟨w, hw⟩ := hdvd
  have hFp : Nat.fib (2 * n + 1) = Nat.fib (2 * n - 1) + Nat.fib (2 * n) := by
    have := Nat.fib_add_two (n := 2 * n - 1)
    rwa [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at this
  have hFpos : (0 : ℝ) < Nat.fib (2 * n) := by
    have : 0 < Nat.fib (2 * n) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast this
  have hψφ := Real.fib_succ_sub_goldenRatio_mul_fib (2 * n)
  have hψpos : 0 < ψ ^ (2 * n) := Even.pow_pos ⟨n, by ring⟩ Real.goldenConj_ne_zero
  have hprod : φ ^ (2 * n) * ψ ^ (2 * n) = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, pow_mul]
    norm_num
  have hF5 : (Nat.fib (2 * n) : ℝ) * √5 = φ ^ (2 * n) - ψ ^ (2 * n) := by
    rw [Real.coe_fib_eq]
    field_simp
  have hFψ : (Nat.fib (2 * n) : ℝ) * ψ ^ (2 * n) < 1 := by
    have h5 : (1 : ℝ) < √5 := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have e : (Nat.fib (2 * n) : ℝ) * ψ ^ (2 * n) * √5 = 1 - (ψ ^ (2 * n)) ^ 2 := by
      linear_combination ψ ^ (2 * n) * hF5 + hprod
    by_contra hge
    push Not at hge
    have := mul_le_mul_of_nonneg_right hge (Real.sqrt_nonneg 5)
    linarith [sq_nonneg (ψ ^ (2 * n))]
  have hc1 : ((c : ℝ) + 1) ≤ Nat.fib (2 * n) := by exact_mod_cast hc
  have hε : ((c : ℝ) + 1) * ψ ^ (2 * n) < 1 := by
    have := mul_le_mul_of_nonneg_right hc1 hψpos.le
    linarith
  have hε0 : 0 < ((c : ℝ) + 1) * ψ ^ (2 * n) := by positivity
  have hb1' : (Nat.fib (2 * n - 1) : ℝ) ≤ b := by exact_mod_cast hb1
  have hb2' : (b : ℝ) + 1 ≤ Nat.fib (2 * n + 1) := by exact_mod_cast hb2
  have hFp' : (Nat.fib (2 * n + 1) : ℝ) = Nat.fib (2 * n - 1) + Nat.fib (2 * n) := by
    exact_mod_cast hFp
  have hw' : (c : ℝ) * Nat.fib (2 * n - 1) + b = Nat.fib (2 * n) * w := by exact_mod_cast hw
  have key : ((c : ℝ) + 1) * φ = (((c : ℝ) + w) * Nat.fib (2 * n) +
      ((Nat.fib (2 * n + 1) : ℝ) - b - ((c : ℝ) + 1) * ψ ^ (2 * n))) / Nat.fib (2 * n) := by
    rw [eq_div_iff hFpos.ne']
    linear_combination (-((c : ℝ) + 1)) * hψφ + hw' + (c : ℝ) * hFp'
  have hfr : Int.fract (((c : ℝ) + 1) * φ) =
      ((Nat.fib (2 * n + 1) : ℝ) - b - ((c : ℝ) + 1) * ψ ^ (2 * n)) / Nat.fib (2 * n) := by
    rw [Int.fract_eq_iff]
    refine ⟨div_nonneg (by linarith) hFpos.le, (div_lt_one hFpos).mpr (by linarith),
      c + w, ?_⟩
    rw [key, add_div, mul_div_assoc, div_self hFpos.ne', mul_one]
    push_cast
    ring
  rw [hfr, div_mul_cancel₀ _ hFpos.ne']
  constructor <;> linarith

-- The interval `Ξ_n` ends at `L_{2n+1} = L_{2n} + L_{2n-1}`.
private theorem lucas_odd (n : ℕ) (hn : 1 ≤ n) :
    lucasNumber (2 * n + 1) = lucasNumber (2 * n) + lucasNumber (2 * n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
    Nat.add_sub_cancel]
  rfl

/-! ### The two ends of `Ξ_n` -/

-- `φ ^ (2n+1) - φ ^ (-(2n+1)) = L_{2n+1}`.
private theorem odd_value (n : ℕ) :
    φ ^ (2 * (n : ℤ) + 1) - φ ^ (-(2 * (n : ℤ) + 1)) = (lucasNumber (2 * n + 1) : ℝ) := by
  have h₁ := BasePhiLucasPowers.pair_value n
  have h₂ := BasePhiLucasPowers.pair_value (n + 1)
  have h₃ := pow_add_prev (2 * (n : ℤ) + 1)
  have h₄ := pow_add_prev (-(2 * (n : ℤ) + 1))
  have hL : lucasNumber (2 * (n + 1)) = lucasNumber (2 * n + 1) + lucasNumber (2 * n) := rfl
  have e₁ : φ ^ (2 * ((n + 1 : ℕ) : ℤ)) = φ ^ (2 * (n : ℤ) + 1 + 1) := by
    congr 1
  have e₂ : φ ^ (-(2 * ((n + 1 : ℕ) : ℤ))) = φ ^ (-(2 * (n : ℤ) + 1) - 1) := by
    congr 1
  rw [e₁, e₂, hL, Nat.cast_add] at h₂
  rw [show 2 * (n : ℤ) + 1 - 1 = 2 * (n : ℤ) by ring] at h₃
  rw [show -(2 * (n : ℤ) + 1) + 1 = -(2 * (n : ℤ)) by ring] at h₄
  linarith

-- `1 + ∑_{i < n} L_{2i+2} = L_{2n+1}`.
private theorem sum_lucas_even (n : ℕ) :
    ∑ i ∈ Finset.range n, lucasNumber (2 * i + 2) + 1 = lucasNumber (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hL : lucasNumber (2 * (n + 1) + 1) = lucasNumber (2 * n + 2) + lucasNumber (2 * n + 1) :=
      rfl
    rw [Finset.sum_range_succ, hL]
    omega

-- The negative powers `φ ^ (-1), φ ^ (-3), …, φ ^ (-(2n-1))` and `φ ^ (-2n)` sum to one.
private theorem sum_odd_neg (n : ℕ) :
    ∑ i ∈ Finset.range n, φ ^ (-(2 * (i : ℤ) + 1)) + φ ^ (-(2 * (n : ℤ))) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := pow_add_prev (-(2 * (n : ℤ) + 1))
    rw [show -(2 * (n : ℤ) + 1) - 1 = -(2 * ((n + 1 : ℕ) : ℤ)) by push_cast; ring,
      show -(2 * (n : ℤ) + 1) + 1 = -(2 * (n : ℤ)) by ring] at h
    linarith

-- The even positions from `-2n` to `2n` give a base phi expansion of `L_{2n+1}`.
private theorem even_expansion (n : ℕ) :
    IsBasePhiExpansion (lucasNumber (2 * n + 1))
      (insert 0 ((Finset.range n).image (fun i : ℕ => 2 * (i : ℤ) + 2) ∪
        (Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 2)))) := by
  refine ⟨?_, ?_⟩
  · apply isBergmanExpansion_iff.mpr
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hi hj
    rcases hi with rfl | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;>
      rcases hj with h | ⟨b, -, h⟩ | ⟨b, -, h⟩ <;> omega
  · have h0 : (0 : ℤ) ∉ (Finset.range n).image (fun i : ℕ => 2 * (i : ℤ) + 2) ∪
        (Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 2)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists,
        not_and]
      exact ⟨fun a _ => by omega, fun a _ => by omega⟩
    have hdisj : Disjoint ((Finset.range n).image (fun i : ℕ => 2 * (i : ℤ) + 2))
        ((Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 2))) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_range]
      rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
      omega
    rw [basePhiValue_eq_sum, Finset.sum_insert h0, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_add_distrib,
      ← sum_lucas_even, Nat.cast_add, Nat.cast_sum, Nat.cast_one, zpow_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2 * i + 2 = 2 * (i + 1) by ring, ← BasePhiLucasPowers.pair_value (i + 1)]
    push_cast
    ring_nf

-- The positions `2n + 1`, `-1, -3, …, -(2n-1)` and `-2n - 2` give a base phi expansion of
-- `L_{2n+1} + 1`.
private theorem odd_expansion (n : ℕ) :
    IsBasePhiExpansion (lucasNumber (2 * n + 1) + 1)
      (insert (2 * (n : ℤ) + 1) (insert (-(2 * (n : ℤ) + 2))
        ((Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 1))))) := by
  refine ⟨?_, ?_⟩
  · apply isBergmanExpansion_iff.mpr
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hi hj
    rcases hi with rfl | rfl | ⟨a, ha, rfl⟩ <;>
      rcases hj with h | h | ⟨b, hb, h⟩ <;> omega
  · have h₁ : -(2 * (n : ℤ) + 2) ∉ (Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 1)) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      exact fun a _ => by omega
    have h₂ : 2 * (n : ℤ) + 1 ∉ insert (-(2 * (n : ℤ) + 2))
        ((Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
        not_and]
      exact ⟨by omega, fun a _ => by omega⟩
    have h₃ := pow_add_prev (-(2 * (n : ℤ) + 1))
    rw [show -(2 * (n : ℤ) + 1) - 1 = -(2 * (n : ℤ) + 2) by ring,
      show -(2 * (n : ℤ) + 1) + 1 = -(2 * (n : ℤ)) by ring] at h₃
    rw [basePhiValue_eq_sum, Finset.sum_insert h₂, Finset.sum_insert h₁,
      Finset.sum_image (fun a _ b _ h => by omega), Nat.cast_add, Nat.cast_one,
      ← odd_value]
    linarith [sum_odd_neg n]

-- At the start `L_{2n-1} + 1` of `Ξ_n` the weight is `F_{2n-1}`.
private theorem bval_start (n : ℕ) (hn : 1 ≤ n) {S : Finset ℤ}
    (h : IsBasePhiExpansion (lucasNumber (2 * n - 1) + 1) S) :
    bval S = Nat.fib (2 * n - 1) := by
  have h' : IsBasePhiExpansion (lucasNumber (2 * (n - 1) + 1) + 1) S := by
    rwa [show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  have hS := (IsBasePhiExpansion.iff_eq_of_bergman_value (odd_expansion (n - 1)).1
    (odd_expansion (n - 1)).2).mp h'
  have hf : S.filter (0 ≤ ·) = {2 * ((n - 1 : ℕ) : ℤ) + 1} := by
    rw [hS]
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | ⟨a, -, rfl⟩, hi⟩ <;> omega
    · rintro rfl
      exact ⟨Or.inl rfl, by omega⟩
  rw [bval, hf, Finset.sum_singleton]
  congr 1
  omega

-- At the end `L_{2n+1}` of `Ξ_n` the weight is `F_{2n+1} - 1`.
private theorem bval_end (n : ℕ) {S : Finset ℤ}
    (h : IsBasePhiExpansion (lucasNumber (2 * n + 1)) S) :
    bval S + 1 = Nat.fib (2 * n + 1) := by
  have hS := (IsBasePhiExpansion.iff_eq_of_bergman_value (even_expansion n).1
    (even_expansion n).2).mp h
  have hf : S.filter (0 ≤ ·) =
      insert 0 ((Finset.range n).image (fun i : ℕ => 2 * (i : ℤ) + 2)) := by
    rw [hS]
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨rfl | ⟨a, ha, rfl⟩ | ⟨a, -, rfl⟩, hi⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha, rfl⟩
      · omega
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨Or.inl rfl, le_rfl⟩
      · exact ⟨Or.inr (Or.inl ⟨a, ha, rfl⟩), by omega⟩
  have h0 : (0 : ℤ) ∉ (Finset.range n).image (fun i : ℕ => 2 * (i : ℤ) + 2) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    exact fun a _ => by omega
  rw [bval, hf, Finset.sum_insert h0, Finset.sum_image (fun a _ b _ h => by omega),
    ← sum_fib_even]
  simp only [Int.toNat_zero, Nat.fib_zero, zero_add]
  congr 1

-- Discrete intermediate values for a function with steps at most one.
private theorem ivt (f : ℕ → ℕ) (lo : ℕ) (hstep : ∀ N, f (N + 1) ≤ f N + 1) (d : ℕ) :
    ∀ t, f lo ≤ t → t ≤ f (lo + d) → ∃ N, lo ≤ N ∧ N ≤ lo + d ∧ f N = t := by
  induction d with
  | zero => exact fun t h1 h2 => ⟨lo, le_rfl, le_rfl, le_antisymm h1 (by simpa using h2)⟩
  | succ d ih =>
    intro t h1 h2
    by_cases h : t ≤ f (lo + d)
    · obtain ⟨N, a, b, e⟩ := ih t h1 h
      exact ⟨N, a, by omega, e⟩
    · have := hstep (lo + d)
      rw [← add_assoc] at h2
      exact ⟨lo + d + 1, by omega, by omega, by omega⟩

end basePhi_negative_part_order_rotation

open basePhi_negative_part_order_rotation in
/-- **The codes of the negative parts follow the golden rotation.** Let $n \ge 1$, write $\varphi$
for the golden ratio, $F_k$ for the Fibonacci numbers and $L_k$ for the Lucas numbers, and let
$c$ be a function from the natural numbers to the natural numbers such that
$c(N) = \sum_{i \in S,\, i < 0} F_{i+2n}$ (with $F_k$ read as $0$ for $k < 0$) whenever $S$ is a
base phi expansion of $N$. List the values $c(N)$ for $N = L_{2n-1} + 1, \dots, L_{2n+1}$ (the
interval $\Xi_n$) in increasing order of $N$, and merge every run of equal consecutive values
into a single entry. The resulting list is a permutation of $0, 1, \dots, F_{2n} - 1$, and the
fractional parts $\{(k+1)\varphi\}$ of its entries $k$ strictly decrease along it: if $k$ comes
before $k'$, then $\{(k'+1)\varphi\} < \{(k+1)\varphi\}$.

This list is the paper's permutation $\Pi^\beta_{2n}$ (the codes $C(N)$ of the negative parts
$\beta^-(N)$, tridents merged, as in Theorem 11), and the statement says it is the order in
which the first $F_{2n}$ iterates of the rotation $z \mapsto \exp(2\pi i(z - \varphi))$ occur on
the circle, the entry $k$ standing for the iterate number $k + 1$. This is the reading fixed by
the paper's worked case $n = 3$, where $\Pi^\beta_6 = 7\,2\,5\,0\,3\,6\,1\,4$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 12 (`integers-2024-A24-thm-12`). -/
public theorem basePhi_negative_part_order_rotation (n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℕ)
    (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * n).toNat) :
    (((List.range' (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n))).map c).destutter
        (· ≠ ·)).Perm (List.range (Nat.fib (2 * n))) ∧
      (((List.range' (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n))).map c).destutter
        (· ≠ ·)).Pairwise
          (fun i j => Int.fract (((j : ℝ) + 1) * φ) < Int.fract (((i : ℝ) + 1) * φ)) := by
  classical
  choose E hE using exists_expansion
  have hcE : ∀ N, c N = code n (E N) := fun N => hc N (E N) (hE N)
  have hL := lucas_odd n hn
  set lo := lucasNumber (2 * n - 1) + 1 with hlo
  set F := Nat.fib (2 * n) with hF
  have hFp : Nat.fib (2 * n + 1) = Nat.fib (2 * n - 1) + F := by
    have := Nat.fib_add_two (n := 2 * n - 1)
    rwa [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at this
  -- Monotonicity and steps of the weight `B N` of the positive part.
  have hmono : ∀ N N', N ≤ N' → bval (E N) ≤ bval (E N') := by
    intro N N' hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact bval_mono (hE N) (hE N') hlt
  have hstep : ∀ N, bval (E (N + 1)) ≤ bval (E N) + 1 := fun N => bval_step (hE N) (hE (N + 1))
  have hBlo := bval_start n hn (hE lo)
  have hBhi := bval_end n (hE (lucasNumber (2 * n + 1)))
  -- The facts at each `N ∈ Ξ_n`.
  have hmemΞ : ∀ N, N ∈ List.range' lo (lucasNumber (2 * n)) ↔
      lo ≤ N ∧ N ≤ lucasNumber (2 * n + 1) := by
    intro N
    rw [List.mem_range'_1]
    omega
  have hrange : ∀ N, lo ≤ N → N ≤ lucasNumber (2 * n + 1) →
      Nat.fib (2 * n - 1) ≤ bval (E N) ∧ bval (E N) + 1 ≤ Nat.fib (2 * n + 1) := by
    intro N h1 h2
    exact ⟨hBlo ▸ hmono _ _ h1, hBhi ▸ Nat.add_le_add_right (hmono _ _ h2) 1⟩
  have hkey : ∀ N, lo ≤ N → N ≤ lucasNumber (2 * n + 1) →
      c N < F ∧ (F : ℤ) ∣ c N * Nat.fib (2 * n - 1) + bval (E N) ∧
        (Nat.fib (2 * n + 1) : ℝ) - bval (E N) - 1 <
          Int.fract (((c N : ℝ) + 1) * φ) * F ∧
        Int.fract (((c N : ℝ) + 1) * φ) * F < (Nat.fib (2 * n + 1) : ℝ) - bval (E N) := by
    intro N h1 h2
    obtain ⟨hmem, hlow⟩ := lowest n hn h1 h2 (hE N)
    have hlt := code_lt n hn (hE N).1 hmem hlow
    have hdvd := fib_dvd n hn (hE N) hlow
    obtain ⟨hb1, hb2⟩ := hrange N h1 h2
    rw [hcE N]
    exact ⟨hlt, hdvd, fract_bounds n hn hlt hdvd hb1 hb2⟩
  have hFpos : (0 : ℝ) < F := by
    have : 0 < F := Nat.fib_pos.mpr (by omega)
    exact_mod_cast this
  have hcop : IsCoprime (F : ℤ) (Nat.fib (2 * n - 1) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    have := Nat.fib_coprime_fib_succ (2 * n - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega] at this
    exact this.symm
  -- Codes with the same residue class are equal.
  have hcongr : ∀ u v t : ℕ, u < F → v < F → (F : ℤ) ∣ u * Nat.fib (2 * n - 1) + t →
      (F : ℤ) ∣ v * Nat.fib (2 * n - 1) + t → u = v := by
    intro u v t hu hv hdu hdv
    have hd : (F : ℤ) ∣ ((u : ℤ) - v) * Nat.fib (2 * n - 1) := by
      have := dvd_sub hdu hdv
      rwa [show (u : ℤ) * Nat.fib (2 * n - 1) + t - (v * Nat.fib (2 * n - 1) + t) =
        ((u : ℤ) - v) * Nat.fib (2 * n - 1) by ring] at this
    have h0 := Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_right hd)
      (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  -- The relation along the list.
  let y : ℕ → ℝ := fun u => Int.fract (((u : ℝ) + 1) * φ)
  let r : ℕ → ℕ → Prop := fun u v => u = v ∨ y v < y u
  have hpair : ((List.range' lo (lucasNumber (2 * n))).map c).Pairwise r := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range' (s := lo) (n := lucasNumber (2 * n))).imp_of_mem ?_
    intro N N' hN hN' hlt
    rw [hmemΞ] at hN hN'
    obtain ⟨k1, d1, l1, u1⟩ := hkey N hN.1 hN.2
    obtain ⟨k2, d2, l2, u2⟩ := hkey N' hN'.1 hN'.2
    rcases (hmono N N' hlt.le).eq_or_lt with heq | hblt
    · left
      exact hcongr _ _ _ k1 k2 d1 (heq ▸ d2)
    · right
      have hb : (bval (E N) : ℝ) + 1 ≤ bval (E N') := by exact_mod_cast hblt
      have := lt_of_lt_of_le (lt_of_lt_of_le u2 (by linarith)) l1.le
      exact lt_of_mul_lt_mul_right (by linarith) hFpos.le
  have hanti : Std.Antisymm r := ⟨fun a b h1 h2 => by
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · exact absurd (h1.trans h2) (lt_irrefl _)⟩
  rw [@List.Pairwise.destutter_eq_dedup ℕ _ r hanti _ hpair]
  constructor
  · rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _) List.nodup_range]
    intro k
    rw [List.mem_dedup, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨N, hN, rfl⟩
      rw [hmemΞ] at hN
      exact (hkey N hN.1 hN.2).1
    · intro hk
      -- The target weight `t` with `F ∣ k F_{2n-1} + t` and `F_{2n-1} ≤ t < F_{2n+1}`.
      set s : ℤ := (-(((k : ℤ) + 1) * Nat.fib (2 * n - 1))) % F with hs
      have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
      have hs1 : s < F := Int.emod_lt_of_pos _ (by omega)
      have hdvdk : (F : ℤ) ∣ k * Nat.fib (2 * n - 1) + (Nat.fib (2 * n - 1) + s.toNat : ℕ) := by
        refine ⟨-((-(((k : ℤ) + 1) * Nat.fib (2 * n - 1))) / F), ?_⟩
        push_cast
        rw [Int.toNat_of_nonneg hs0, hs, Int.emod_def]
        ring
      have hlo_le : lo ≤ lucasNumber (2 * n + 1) := by
        have h1 := lucasNumber_add_one_eq_fib_add_fib (2 * n - 1)
        have h2 := Nat.fib_pos.mpr (show 0 < 2 * n - 1 + 2 by omega)
        rw [show 2 * n - 1 + 1 = 2 * n by omega] at h1
        omega
      obtain ⟨N, hN1, hN2, hNt⟩ := ivt (fun N => bval (E N)) lo hstep
        (lucasNumber (2 * n + 1) - lo) (Nat.fib (2 * n - 1) + s.toNat)
        (by omega) (by rw [Nat.add_sub_cancel' hlo_le]; omega)
      rw [Nat.add_sub_cancel' hlo_le] at hN2
      have hNt' : bval (E N) = Nat.fib (2 * n - 1) + s.toNat := hNt
      obtain ⟨k1, d1, -, -⟩ := hkey N hN1 hN2
      rw [hNt'] at d1
      exact ⟨N, (hmemΞ N).mpr ⟨hN1, hN2⟩, hcongr _ _ _ k1 hk d1 hdvdk⟩
  · rw [bind_pure_comp, List.map_eq_map, List.pairwise_map]
    refine ((hpair.sublist (List.dedup_sublist _)).and (List.nodup_dedup _)).imp ?_
    rintro u v ⟨h1 | h1, h2⟩
    · exact absurd h1 h2
    · exact h1

end

end MetaMathlibExt
