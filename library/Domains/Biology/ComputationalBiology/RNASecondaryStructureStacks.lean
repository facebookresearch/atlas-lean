/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.Asymptotics.BenderProductCoefficient

/-!
# The average number of stacks of RNA secondary structures

Hofacker, Schuster and Stadler (1998), Theorem 4.19: summed over the secondary structures on `n`
points with minimum hairpin size `m`, the number `N_n` of stacks (maximal runs of stacked pairs
`(p, q), (p + 1, q - 1), …`) satisfies `(N_n / S_n) / n → (1 - α)²(1 + α) / (2 + m - 2mα)`, where
`S_n` is the number of structures and `α` is the smallest positive root of
`∑_{k=0}^{m+1} x^k - 4x = 0`. This file defines the stack count `stackCount` and proves this
limit as `tendsto_stacks`, the statement recorded in
`WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted`, whose namespace
both declarations keep.

## Main definitions

* `stackCount P`: the number of stacks of `P`, counted by the outermost pair of each run.

## Main results

* `tendsto_stacks`: for every minimum hairpin size `m`,
  `(N_n / S_n) / n → (1 - α)²(1 + α) / (2 + m - 2mα)`.

## Proof

The proof is derived here, by generating functions and Bender's lemma
(`MathlibExt.Analysis.Asymptotics.BenderProductCoefficient`); it does not follow the source's
argument. Write `s`, `P` and `N` for the generating functions of `S_n`, of the numbers `P_n` of
base pairs summed over all structures, and of `N_n`.

1. Weighting each pair by the dual number `1 + ε` in the inside recursion
   (`Cslib.Bioinformatics.RNA.PartitionFunction.inside_eq_sum`) gives Waterman's recursion for
   `S_n` and a recursion for `P_n`. With `q = 1 - x + x² ∑_{j<m} x^j` and `Y = q - 2x² s`, they
   give `x² s² - q s + 1 = 0`, `Y² = q² - 4x²` and `P Y = (1 - x) s - 1`.
2. Removing the outer pair of a marked stacked pair (a pair `(p, q)` with `(p - 1, q + 1)` also a
   pair) and its two points is a bijection onto the structures on `n - 2` points with a marked
   pair. So `N_n = P_n - P_{n-2}`, and `N Y = (1 - x²)((1 - x) s - 1)`.
3. `q² - 4x² = p r` with `p = ∑_{k<m+2} x^k - 4x` and `r = ∑_{k<m+2} x^k`. Every root `z` of `p`
   satisfies `(1 - 2z)² = z^(m+2)`, so `α` is the only root of `p` in the closed disc of radius
   `α`, and a simple one; the roots of `r` lie on the unit circle. Hence `p r = (1 - x / α) E`
   for a polynomial `E` with no root in a disc of radius greater than `α`. The series
   `A = Y (1 - x / α)^(-1/2)` satisfies `A² = E`, so over `ℂ` it is the product of the binomial
   series `(1 - x / z)^(1/2)` over the roots `z` of `E`, and `A` and `A⁻¹` converge beyond `α`.
4. For large `n`, `S_n = -[x^(n+2)] Y / 2` with `Y = A (1 - x / α)^(1/2)`, and
   `2 N_n = [x^(n+2)] G (1 - x / α)^(-1/2)` with `G = (1 - x²)((1 - x) q - 2x²) A⁻¹`. The
   coefficients `d_k` of `(1 - x / α)^(1/2)` and `c_k = (1 - 2k) d_k` of `(1 - x / α)^(-1/2)`
   have ratios `d_{k-1} / d_k → α` and `c_{k-1} / c_k → α`, so Bender's lemma gives
   `[x^k] Y ~ A(α) d_k` and `[x^k] G (1 - x / α)^(-1/2) ~ G(α) c_k`. Then `(N_n / S_n) / n` tends
   to `2 G(α) / A(α) = 2 g(α) / E(α)` with `g = (1 - x²)((1 - x) q - 2x²)`, and
   `q(α) = 2α` and `E(α) = 4α (1 - 2α)(2 + m - 2mα) / (1 - α)` give the stated limit.

## References

* I. L. Hofacker, P. Schuster and P. F. Stadler, "Combinatorics of RNA secondary structures",
  Discrete Applied Mathematics 88 (1998) 207–237, doi:10.1016/S0166-218X(98)00073-0,
  Theorem 4.19.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted

open Classical in
/-- The number of **stacks** of `P`: base pairs `(p, q)` such that `(p - 1, q + 1)` is not a pair
of `P` (the outermost pair of each maximal run of stacked pairs). -/
noncomputable def stackCount (P : Finset (ℕ × ℕ)) : ℕ :=
  (P.filter fun p => ¬ (1 ≤ p.1 ∧ (p.1 - 1, p.2 + 1) ∈ P)).card

end WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted

namespace Domains.Biology.ComputationalBiology.RNASecondaryStructureStacks

open Cslib.Bioinformatics.RNA.PartitionFunction Filter Topology PowerSeries
open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics (structs S total)
open WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted
  (alpha stackCount)

/-! ### Waterman's recursion with a weight per pair -/

-- Waterman's recursion with a weight `c` per base pair, over a commutative semiring.
private def watW {R : Type*} [CommSemiring R] (m : ℕ) (c : R) : ℕ → R
  | 0 => 1
  | n + 1 =>
      watW m c n +
        ∑ k : Fin n, if m ≤ k.val then c * watW m c k.val * watW m c (n - 1 - k.val) else 0
  termination_by n => n
  decreasing_by all_goals omega

-- The sum over the structures on `n` points of `c ^ |P|` is `watW m c n`.
private theorem sum_pow_card {R : Type*} [CommSemiring R] (m n : ℕ) (c : R) :
    ∑ P ∈ structs m n, c ^ P.card = watW m c n := by
  have hsum : ∑ P ∈ structs m n, c ^ P.card =
      inside (fun _ _ : Unit => True) m (List.replicate n ()) (fun _ _ => c) 0
        (List.replicate n ()).length := by
    rw [inside_eq_sum_structures]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp [weight]
  have key : ∀ len i, i + len ≤ n →
      inside (fun _ _ : Unit => True) m (List.replicate n ()) (fun _ _ => c) i len =
        watW m c len := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro i hi
      cases len with
      | zero => simp [inside, watW]
      | succ len =>
        rw [inside, watW, ih len (by omega) (i + 1) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := k.isLt
        have hc : CanPair (fun _ _ : Unit => True) (List.replicate n ()) i (i + 1 + k.val) := by
          refine ⟨(), (), ?_, ?_, trivial⟩ <;> rw [List.getElem?_replicate, ite_eq_left (by omega)]
        simp only [hc, and_true]
        split_ifs
        · rw [ih k.val (by omega) (i + 1) (by omega),
            ih (len - 1 - k.val) (by omega) (i + k.val + 2) (by omega)]
        · rfl
  rw [hsum, key _ 0 (by simp)]
  simp

open DualNumber in
-- The weighted count with the dual-number weight `1 + ε` per pair.
private noncomputable def wd (m n : ℕ) : DualNumber ℝ :=
  watW m (1 + ε) n

-- `Sv m n`: the number of structures; `Pv m n`: the total number of pairs.
private noncomputable def Sv (m n : ℕ) : ℝ :=
  (wd m n).fst

private noncomputable def Pv (m n : ℕ) : ℝ :=
  (wd m n).snd

open DualNumber in
private theorem sum_dual (m n : ℕ) :
    ∑ P ∈ structs m n, (1 + ε : DualNumber ℝ) ^ P.card = wd m n :=
  sum_pow_card m n _

private theorem S_eq_Sv (m n : ℕ) : S m n = Sv m n := by
  rw [Sv, ← sum_dual, TrivSqZeroExt.fst_sum, S]
  simp [TrivSqZeroExt.fst_pow]

private theorem total_card_eq_Pv (m n : ℕ) : total m n Finset.card = Pv m n := by
  rw [Pv, ← sum_dual, TrivSqZeroExt.snd_sum, total]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp [TrivSqZeroExt.snd_pow]

private theorem Sv_zero (m : ℕ) : Sv m 0 = 1 := by
  simp [Sv, wd, watW]

private theorem Pv_zero (m : ℕ) : Pv m 0 = 0 := by
  simp [Pv, wd, watW]

private theorem Sv_succ (m n : ℕ) :
    Sv m (n + 1) = Sv m n +
      ∑ k : Fin n, if m ≤ k.val then Sv m k.val * Sv m (n - 1 - k.val) else 0 := by
  simp only [Sv, wd]
  rw [watW, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem Pv_succ (m n : ℕ) :
    Pv m (n + 1) = Pv m n +
      ∑ k : Fin n, if m ≤ k.val then
        (Sv m k.val * Sv m (n - 1 - k.val) + Pv m k.val * Sv m (n - 1 - k.val) +
          Sv m k.val * Pv m (n - 1 - k.val)) else 0 := by
  simp only [Sv, Pv, wd]
  rw [watW, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, DualNumber.fst_eps,
      DualNumber.snd_eps]
    ring
  · simp

-- No pair fits on fewer than `m + 2` points.
private theorem Sv_Pv_small (m : ℕ) : ∀ j, j < m + 2 → Sv m j = 1 ∧ Pv m j = 0 := by
  intro j
  induction j with
  | zero => intro _; exact ⟨Sv_zero m, Pv_zero m⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hz : ∀ k : Fin j, ¬ m ≤ k.val := fun k => by have := k.isLt; omega
    refine ⟨?_, ?_⟩
    · rw [Sv_succ, h1]
      simp [hz]
    · rw [Pv_succ, h2]
      simp [hz]

/-! ### Generating functions -/

-- A sum over `Fin (n + 1)` restricted to `m ≤ k` is a coefficient of a product of power series.
private theorem fin_sum_eq_coeff (m n : ℕ) (u v : ℕ → ℝ) :
    (∑ k : Fin (n + 1), if m ≤ k.val then u k.val * v (n - k.val) else 0) =
      coeff n ((mk u - trunc m (mk u) : ℝ⟦X⟧) * mk v) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun k => if m ≤ k then u k * v (n - k) else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_sub, coeff_mk, Polynomial.coeff_coe, coeff_trunc]
  split_ifs <;> first | omega | ring

-- The generating function `s` of the numbers of structures.
private noncomputable def sS (m : ℕ) : ℝ⟦X⟧ :=
  mk (Sv m)

-- The generating function of the total numbers of pairs.
private noncomputable def sP (m : ℕ) : ℝ⟦X⟧ :=
  mk (Pv m)

-- The truncation `∑_{j < m} S_j X^j`.
private noncomputable def tS (m : ℕ) : ℝ⟦X⟧ :=
  (trunc m (sS m) : ℝ⟦X⟧)

private theorem trunc_sP (m : ℕ) : (trunc m (sP m) : ℝ⟦X⟧) = 0 := by
  ext j
  simp only [Polynomial.coeff_coe, coeff_trunc, sP, coeff_mk, map_zero]
  split_ifs with h
  · exact (Sv_Pv_small m j (by omega)).2
  · rfl

private theorem coeff_X_sq_mul_succ (n : ℕ) (F : ℝ⟦X⟧) :
    coeff (n + 1 + 1) (X ^ 2 * F) = coeff n F := by
  rw [coeff_X_pow_mul', ite_eq_left (by omega)]
  congr 1

private theorem fin_sum_three (m n : ℕ) (f g h : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), if m ≤ k.val then f k + g k + h k else 0) =
      (∑ k : Fin (n + 1), if m ≤ k.val then f k else 0) +
        (∑ k : Fin (n + 1), if m ≤ k.val then g k else 0) +
        (∑ k : Fin (n + 1), if m ≤ k.val then h k else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem sS_eq (m : ℕ) :
    sS m = 1 + X * sS m + X ^ 2 * ((sS m - tS m) * sS m) := by
  ext n
  rcases n with _ | n
  · simp [sS, Sv_zero]
  · rw [map_add, map_add, coeff_succ_X_mul, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add]
    simp only [sS, coeff_mk, tS]
    rw [Sv_succ]
    rcases n with _ | n
    · simp [coeff_X_pow_mul']
    · rw [coeff_X_sq_mul_succ, Nat.add_sub_cancel, fin_sum_eq_coeff m n (Sv m) (Sv m)]

private theorem sP_eq (m : ℕ) :
    sP m = X * sP m +
      X ^ 2 * ((sS m - tS m) * sS m + sP m * sS m + (sS m - tS m) * sP m) := by
  ext n
  rcases n with _ | n
  · simp [sP, Pv_zero]
  · rw [map_add, coeff_succ_X_mul]
    simp only [sP, coeff_mk]
    rw [Pv_succ]
    rcases n with _ | n
    · simp [coeff_X_pow_mul']
    · have hP : (mk (Pv m) - trunc m (mk (Pv m)) : ℝ⟦X⟧) = mk (Pv m) := by
        have := trunc_sP m
        simp only [sP] at this
        rw [this, sub_zero]
      rw [coeff_X_sq_mul_succ, Nat.add_sub_cancel, fin_sum_three,
        fin_sum_eq_coeff m n (Sv m) (Sv m), fin_sum_eq_coeff m n (Pv m) (Sv m),
        fin_sum_eq_coeff m n (Sv m) (Pv m), hP]
      simp only [sS, tS, map_add]

/-! ### The quadratic equation and the discriminant -/

-- `q = 1 - X + X² ∑_{j < m} S_j X^j` and `Y = q - 2 X² s`, a square root of `q² - 4X²`.
private noncomputable def qS (m : ℕ) : ℝ⟦X⟧ :=
  1 - X + X ^ 2 * tS m

private noncomputable def yS (m : ℕ) : ℝ⟦X⟧ :=
  qS m - 2 * X ^ 2 * sS m

private theorem quad (m : ℕ) : X ^ 2 * sS m ^ 2 - qS m * sS m + 1 = 0 := by
  have h := sS_eq m
  simp only [qS]
  linear_combination (-1 : ℝ⟦X⟧) * h

private theorem yS_sq (m : ℕ) : yS m ^ 2 = qS m ^ 2 - 4 * X ^ 2 := by
  have h := quad m
  simp only [yS]
  linear_combination (4 * X ^ 2 : ℝ⟦X⟧) * h

private theorem sP_mul_yS (m : ℕ) : sP m * yS m = (1 - X) * sS m - 1 := by
  have h1 := sS_eq m
  have h2 := sP_eq m
  simp only [yS, qS]
  linear_combination h2 - h1

private theorem tS_eq (m : ℕ) : tS m = ∑ j ∈ Finset.range m, (X : ℝ⟦X⟧) ^ j := by
  ext j
  simp only [tS, Polynomial.coeff_coe, coeff_trunc, sS, coeff_mk, map_sum, coeff_X_pow]
  rw [Finset.sum_ite_eq (Finset.range m) j (fun _ => (1 : ℝ))]
  simp only [Finset.mem_range]
  split_ifs with h
  · exact (Sv_Pv_small m j (by omega)).1
  · rfl

private theorem qS_eq (m : ℕ) :
    qS m = ∑ k ∈ Finset.range (m + 2), (X : ℝ⟦X⟧) ^ k - 2 * X := by
  rw [qS, tS_eq, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero]
  rw [Finset.sum_congr rfl fun j _ => show (X : ℝ⟦X⟧) ^ (j + 1 + 1) = X ^ 2 * X ^ j by ring]
  ring

/-! ### Stacked pairs -/

-- Membership in `structs m n`, with the conditions on the positions written out.
private theorem mem_structs_iff {m n : ℕ} {P : Finset (ℕ × ℕ)} :
    P ∈ structs m n ↔ (∀ p ∈ P, p.1 + m < p.2 ∧ p.2 < n) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ p ∈ P, ∀ q ∈ P, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)) := by
  rw [structs, mem_structures]
  constructor
  · intro h
    refine ⟨fun p hp => ⟨h.loop p hp, ?_⟩, h.disjoint, h.noncrossing⟩
    obtain ⟨_, _, -, hb, -⟩ := h.compl p hp
    have := (List.getElem?_eq_some_iff.mp hb).1
    simpa using this
  · rintro ⟨hL, hD, hN⟩
    refine ⟨fun p hp => (hL p hp).1, fun p hp => ?_, hD, hN⟩
    have := hL p hp
    refine ⟨(), (), ?_, ?_, trivial⟩ <;> rw [List.getElem?_replicate, ite_eq_left (by omega)]

-- Insert two points, at `a` and after the old position `b`.
private def sh (a b k : ℕ) : ℕ :=
  if k < a then k else if k ≤ b then k + 1 else k + 2

-- Remove the points `a` and `b + 2`.
private def us (a b k : ℕ) : ℕ :=
  if k < a then k else if k ≤ b + 1 then k - 1 else k - 2

-- Enclose the pair `(a, b)` of `P` by a new adjacent pair `(a, b + 2)`.
private def ins (a b : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  insert (a, b + 2) (P.image fun p => (sh a b p.1, sh a b p.2))

-- Remove the pair `(a, b + 2)` of `P` and its two points.
private def del (a b : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (P.erase (a, b + 2)).image fun p => (us a b p.1, us a b p.2)

open Classical in
-- The stacked pairs of `P`: those whose outer neighbour is also a pair of `P`.
private noncomputable def stk (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  P.filter fun p => 1 ≤ p.1 ∧ (p.1 - 1, p.2 + 1) ∈ P

private theorem us_sh (a b k : ℕ) : us a b (sh a b k) = k := by
  unfold us sh; split_ifs <;> omega

private theorem sh_us (a b k : ℕ) (hab : a ≤ b) (h1 : k ≠ a) (h2 : k ≠ b + 2) :
    sh a b (us a b k) = k := by
  unfold us sh; split_ifs <;> omega

private theorem sh_ne (a b k : ℕ) (hab : a ≤ b) : sh a b k ≠ a ∧ sh a b k ≠ b + 2 := by
  unfold sh; split_ifs <;> omega

private theorem ins_mem {m n a b : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ structs m n)
    (hab : (a, b) ∈ P) : ins a b P ∈ structs m (n + 2) := by
  obtain ⟨hL, hD, hN⟩ := mem_structs_iff.mp hP
  have hLab := hL _ hab
  simp only at hLab
  -- facts about a pair `(i, j)` of `P` relative to `(a, b)`
  have rel : ∀ i j, (i, j) ∈ P → (i = a ∧ j = b) ∨
      (i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ ¬ (i < a ∧ a < j ∧ j < b) ∧
        ¬ (a < i ∧ i < b ∧ b < j)) := by
    intro i j hij
    by_cases he : (i, j) = (a, b)
    · left; simpa using he
    · right
      have h1 := hD _ hij _ hab he
      have h2 := hN _ hij _ hab
      have h3 := hN _ hab _ hij
      simp only at h1 h2 h3
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2, h3⟩
  rw [mem_structs_iff]
  simp only [ins, Finset.mem_insert, Finset.mem_image, Prod.exists]
  refine ⟨?_, ?_, ?_⟩
  · rintro p (rfl | ⟨i, j, hij, rfl⟩)
    · simp only; omega
    · have := hL _ hij
      simp only at this ⊢
      unfold sh; split_ifs <;> omega
  · rintro p (rfl | ⟨i, j, hij, rfl⟩) q (rfl | ⟨i', j', hij', rfl⟩) hpq
    · exact absurd rfl hpq
    · have h1 := sh_ne a b i' (by omega)
      have h2 := sh_ne a b j' (by omega)
      simp only
      omega
    · have h1 := sh_ne a b i (by omega)
      have h2 := sh_ne a b j (by omega)
      simp only
      omega
    · have hne : (i, j) ≠ (i', j') := by
        rintro ⟨⟩; exact hpq rfl
      have := hD _ hij _ hij' hne
      have h1 := hL _ hij
      have h2 := hL _ hij'
      simp only at this h1 h2 ⊢
      unfold sh; split_ifs <;> omega
  · rintro p (rfl | ⟨i, j, hij, rfl⟩) q (rfl | ⟨i', j', hij', rfl⟩)
    · simp
    · have hr := rel i' j' hij'
      have h2 := hL _ hij'
      simp only at h2 ⊢
      unfold sh; split_ifs <;> omega
    · have hr := rel i j hij
      have h2 := hL _ hij
      simp only at h2 ⊢
      unfold sh; split_ifs <;> omega
    · have := hN _ hij _ hij'
      have h1 := hL _ hij
      have h2 := hL _ hij'
      simp only at this h1 h2 ⊢
      unfold sh; split_ifs <;> omega

private theorem del_mem {m n a b : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ structs m (n + 2))
    (h2 : (a, b + 2) ∈ P) : del a b P ∈ structs m n := by
  obtain ⟨hL, hD, hN⟩ := mem_structs_iff.mp hP
  have hL2 := hL _ h2
  simp only at hL2
  have rel : ∀ i j, (i, j) ∈ P.erase (a, b + 2) → i + m < j ∧ j < n + 2 ∧
      i ≠ a ∧ i ≠ b + 2 ∧ j ≠ a ∧ j ≠ b + 2 ∧ ¬ (i < a ∧ a < j ∧ j < b + 2) ∧
        ¬ (a < i ∧ i < b + 2 ∧ b + 2 < j) := by
    intro i j hij
    rw [Finset.mem_erase] at hij
    have h0 := hL _ hij.2
    have h3 := hD _ hij.2 _ h2 hij.1
    have h4 := hN _ hij.2 _ h2
    have h5 := hN _ h2 _ hij.2
    simp only at h0 h3 h4 h5
    exact ⟨h0.1, h0.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4, h5⟩
  rw [mem_structs_iff]
  simp only [del, Finset.mem_image, Prod.exists]
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨i, j, hij, rfl⟩
    have := rel i j hij
    simp only
    unfold us; split_ifs <;> omega
  · rintro p ⟨i, j, hij, rfl⟩ q ⟨i', j', hij', rfl⟩ hpq
    have hne : (i, j) ≠ (i', j') := by
      rintro ⟨⟩; exact hpq rfl
    have := hD _ (Finset.mem_of_mem_erase hij) _ (Finset.mem_of_mem_erase hij') hne
    have r1 := rel i j hij
    have r2 := rel i' j' hij'
    simp only at this ⊢
    unfold us; split_ifs <;> omega
  · rintro p ⟨i, j, hij, rfl⟩ q ⟨i', j', hij', rfl⟩
    have := hN _ (Finset.mem_of_mem_erase hij) _ (Finset.mem_of_mem_erase hij')
    have r1 := rel i j hij
    have r2 := rel i' j' hij'
    simp only at this ⊢
    unfold us; split_ifs <;> omega

private theorem del_ins {a b : ℕ} (hab : a ≤ b) (P : Finset (ℕ × ℕ)) :
    del a b (ins a b P) = P := by
  have hnot : (a, b + 2) ∉ P.image (fun p => (sh a b p.1, sh a b p.2)) := by
    simp only [Finset.mem_image, Prod.mk.injEq, not_exists, not_and, Prod.exists]
    intro i j _ h1 _
    exact (sh_ne a b i hab).1 h1
  rw [del, ins, Finset.erase_insert hnot, Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := P)]
  refine Finset.image_congr fun p _ => ?_
  simp [us_sh]

private theorem ins_del {m n a b : ℕ} (hab : a ≤ b) {P : Finset (ℕ × ℕ)}
    (hP : P ∈ structs m (n + 2)) (h2 : (a, b + 2) ∈ P) : ins a b (del a b P) = P := by
  obtain ⟨-, hD, -⟩ := mem_structs_iff.mp hP
  have key : (P.erase (a, b + 2)).image ((fun p : ℕ × ℕ => (sh a b p.1, sh a b p.2)) ∘
      (fun p : ℕ × ℕ => (us a b p.1, us a b p.2))) = P.erase (a, b + 2) := by
    conv_rhs => rw [← Finset.image_id (s := P.erase (a, b + 2))]
    refine Finset.image_congr fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    have h3 := hD _ hp'.2 _ h2 hp'.1
    simp only at h3
    simp only [Function.comp, id]
    rw [sh_us a b p.1 hab h3.1 h3.2.1, sh_us a b p.2 hab h3.2.2.1 h3.2.2.2]
  rw [ins, del, Finset.image_image, key, Finset.insert_erase h2]

-- Pairs with a stacked pair marked, on `n + 2` points, correspond to pairs with a pair marked, on
-- `n` points: remove the outer pair of the stack and its two points.
private theorem sum_card_stk (m n : ℕ) :
    ∑ P ∈ structs m (n + 2), (stk P).card = ∑ P ∈ structs m n, P.card := by
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  symm
  refine Finset.card_bij' (fun x _ => ⟨ins x.2.1 x.2.2 x.1, (x.2.1 + 1, x.2.2 + 1)⟩)
    (fun y _ => ⟨del (y.2.1 - 1) (y.2.2 - 1) y.1, (y.2.1 - 1, y.2.2 - 1)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨P, a, b⟩ hx
    rw [Finset.mem_sigma] at hx ⊢
    obtain ⟨hP, hab⟩ := hx
    have hL := (mem_structs_iff.mp hP).1 _ hab
    simp only at hL
    refine ⟨ins_mem hP hab, ?_⟩
    simp only [stk, Finset.mem_filter]
    refine ⟨?_, by omega, ?_⟩
    · simp only [ins, Finset.mem_insert, Finset.mem_image, Prod.exists]
      right
      refine ⟨a, b, hab, ?_⟩
      unfold sh
      split_ifs <;> first | omega | simp_all
    · simp [ins]
  · rintro ⟨P, p, q⟩ hy
    rw [Finset.mem_sigma] at hy ⊢
    obtain ⟨hP, hpq⟩ := hy
    simp only [stk, Finset.mem_filter] at hpq
    obtain ⟨hpq, hp1, hout⟩ := hpq
    have hL := (mem_structs_iff.mp hP).1 _ hpq
    simp only at hL
    have hout' : (p - 1, q - 1 + 2) ∈ P := by
      rw [show q - 1 + 2 = q + 1 by omega]
      exact hout
    refine ⟨del_mem hP hout', ?_⟩
    simp only [del, Finset.mem_image, Prod.exists]
    refine ⟨p, q, Finset.mem_erase.mpr ⟨?_, hpq⟩, ?_⟩
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
    · unfold us
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · rintro ⟨P, a, b⟩ hx
    rw [Finset.mem_sigma] at hx
    have hL := (mem_structs_iff.mp hx.1).1 _ hx.2
    simp only at hL
    simp only [Nat.add_sub_cancel]
    rw [del_ins (by omega)]
  · rintro ⟨P, p, q⟩ hy
    rw [Finset.mem_sigma] at hy
    obtain ⟨hP, hpq⟩ := hy
    simp only [stk, Finset.mem_filter] at hpq
    obtain ⟨hpq, hp1, hout⟩ := hpq
    have hL := (mem_structs_iff.mp hP).1 _ hpq
    simp only at hL
    have hout' : (p - 1, q - 1 + 2) ∈ P := by
      rw [show q - 1 + 2 = q + 1 by omega]
      exact hout
    simp only
    rw [ins_del (by omega) hP hout', Nat.sub_add_cancel hp1, Nat.sub_add_cancel (by omega)]

private theorem stackCount_add_card_stk (P : Finset (ℕ × ℕ)) :
    stackCount P + (stk P).card = P.card := by
  rw [stackCount, stk, add_comm]
  exact Finset.card_filter_add_card_filter_not _

-- The structures on fewer than two points have no pair.
private theorem eq_empty_of_lt_two {m n : ℕ} (hn : n < 2) {P : Finset (ℕ × ℕ)}
    (hP : P ∈ structs m n) : P = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have := (mem_structs_iff.mp hP).1 p hp
  omega

-- The generating function of the total numbers of stacks.
private noncomputable def sN (m : ℕ) : ℝ⟦X⟧ :=
  mk fun n => total m n stackCount

private theorem total_stackCount (m n : ℕ) :
    total m n stackCount = Pv m n - ∑ P ∈ structs m n, ((stk P).card : ℝ) := by
  rw [← total_card_eq_Pv, total, total, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have := stackCount_add_card_stk P
  rw [eq_sub_iff_add_eq]
  exact_mod_cast this

private theorem sN_eq (m : ℕ) : sN m = (1 - X ^ 2) * sP m := by
  ext n
  rw [sN, coeff_mk, sub_mul, one_mul, map_sub, coeff_X_pow_mul', sP, coeff_mk, total_stackCount]
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel, coeff_mk]
    have := sum_card_stk m k
    congr 1
    rw [← total_card_eq_Pv, total]
    exact_mod_cast this
  · rw [sub_zero, sub_eq_self]
    refine Finset.sum_eq_zero fun P hP => ?_
    rw [eq_empty_of_lt_two (by omega) hP]
    simp [stk]

private theorem sN_mul_yS (m : ℕ) :
    sN m * yS m = (1 - X ^ 2) * ((1 - X) * sS m - 1) := by
  rw [sN_eq, mul_assoc, sP_mul_yS]

/-! ### The smallest positive root `α` -/

-- `(1 - x) (∑_{k < m + 2} x^k - 4x) = (1 - 2x)² - x^(m + 2)`.
private theorem one_sub_mul_p {K : Type*} [CommRing K] (m : ℕ) (x : K) :
    (1 - x) * (∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x) = (1 - 2 * x) ^ 2 - x ^ (m + 2) := by
  have h := geom_sum_mul x (m + 2)
  linear_combination (-1 : K) * h

private theorem alpha_spec (m : ℕ) :
    0 < alpha m ∧ alpha m < 1 / 2 ∧
      ∑ k ∈ Finset.range (m + 2), alpha m ^ k - 4 * alpha m = 0 := by
  set f : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x with hf
  have hcont : Continuous f := by fun_prop
  have h0 : f 0 = 1 := by
    simp only [hf, mul_zero, sub_zero]
    rw [Finset.sum_range_succ']
    simp
  have hhalf : f (1 / 2) < 0 := by
    have hsum : ∑ k ∈ Finset.range (m + 2), (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2) ^ (m + 2) := by
      rw [geom_sum_eq (by norm_num)]
      field_simp
      ring
    have : (0 : ℝ) < (1 / 2) ^ (m + 2) := by positivity
    simp only [hf, hsum]
    linarith
  obtain ⟨c, hc, hroot⟩ : ∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), f c = 0 :=
    intermediate_value_Ioo' (by norm_num) hcont.continuousOn ⟨hhalf, by rw [h0]; norm_num⟩
  set T := {x : ℝ | 0 < x ∧ ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x = 0} with hT
  have hpoly : ∀ x : ℝ, (∑ k ∈ Finset.range (m + 2), (Polynomial.X : Polynomial ℝ) ^ k -
      4 * Polynomial.X).eval x = f x := by
    intro x
    simp [hf, Polynomial.eval_finsetSum]
  have hne : (∑ k ∈ Finset.range (m + 2), (Polynomial.X : Polynomial ℝ) ^ k -
      4 * Polynomial.X) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    rw [hpoly, h0, Polynomial.eval_zero] at this
    exact one_ne_zero this
  have hfin : T.Finite := (Polynomial.finite_setOfPred_isRoot hne).subset fun x hx => by
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hpoly]
    exact hx.2
  have hcT : c ∈ T := ⟨hc.1, hroot⟩
  have hmem : alpha m ∈ T := Set.Nonempty.csInf_mem ⟨c, hcT⟩ hfin
  have hle : alpha m ≤ c := csInf_le ⟨0, fun x hx => hx.1.le⟩ hcT
  exact ⟨hmem.1, by linarith [hc.2], hmem.2⟩

private theorem alpha_pos (m : ℕ) : 0 < alpha m := (alpha_spec m).1

private theorem alpha_lt_half (m : ℕ) : alpha m < 1 / 2 := (alpha_spec m).2.1

private theorem alpha_root (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), alpha m ^ k - 4 * alpha m = 0 := (alpha_spec m).2.2

private theorem alpha_rel (m : ℕ) : (1 - 2 * alpha m) ^ 2 = alpha m ^ (m + 2) := by
  have h := one_sub_mul_p m (alpha m)
  rw [alpha_root, mul_zero] at h
  linarith

-- `α` is the only root of `∑_{k < m + 2} z^k - 4z` in the closed disc of radius `α`.
private theorem eq_alpha_of_root (m : ℕ) {z : ℂ}
    (hz : ∑ k ∈ Finset.range (m + 2), z ^ k - 4 * z = 0) (hle : ‖z‖ ≤ alpha m) :
    z = alpha m := by
  have hα := alpha_lt_half m
  have hα0 := alpha_pos m
  have hrel := alpha_rel m
  have h1 : (1 - 2 * z) ^ 2 = z ^ (m + 2) := by
    have h := one_sub_mul_p m z
    rw [hz, mul_zero] at h
    linear_combination -h
  have h2 : ‖1 - 2 * z‖ ^ 2 = ‖z‖ ^ (m + 2) := by
    rw [← norm_pow, h1, norm_pow]
  set ρ := ‖z‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  -- `‖1 - 2z‖ ≥ 1 - 2ρ ≥ 1 - 2α > 0`
  have h3 : 1 - 2 * ρ ≤ ‖1 - 2 * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (2 * z)
    rw [norm_one, norm_mul, Complex.norm_ofNat] at this
    linarith
  have h4 : ρ ^ (m + 2) ≤ alpha m ^ (m + 2) := pow_le_pow_left₀ hρ0 hle _
  have h5 : (1 - 2 * alpha m) ^ 2 ≤ (1 - 2 * ρ) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have h6 : (1 - 2 * ρ) ^ 2 ≤ ‖1 - 2 * z‖ ^ 2 := pow_le_pow_left₀ (by linarith) h3 _
  have h7 : ρ ^ (m + 2) = alpha m ^ (m + 2) := by linarith
  have hρα : ρ = alpha m := (pow_left_inj₀ hρ0 hα0.le (by omega)).mp h7
  have h8 : ‖1 - 2 * z‖ ^ 2 = (1 - 2 * ρ) ^ 2 := by linarith
  -- equality in the triangle inequality forces `z` to be real and nonnegative
  rw [Complex.sq_norm, Complex.normSq_apply] at h8
  have hρsq : ρ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [hρ, Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im, Complex.one_im,
    Complex.mul_im] at h8
  norm_num at h8
  have hre : z.re = ρ := by nlinarith
  have him : z.im = 0 := by nlinarith
  apply Complex.ext
  · simp [hre, hρα]
  · simp [him]

/-! ### The polynomials `p`, `r` and `E` -/

-- `p = ∑_{k < m + 2} X^k - 4X`, `r = ∑_{k < m + 2} X^k`, so that `q² - 4X² = p r`.
private noncomputable def pPol (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 2), Polynomial.X ^ k - 4 * Polynomial.X

private noncomputable def rPol (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 2), Polynomial.X ^ k

-- `p = (X - α) p₁`.
private noncomputable def p1Pol (m : ℕ) : Polynomial ℝ :=
  pPol m /ₘ (Polynomial.X - Polynomial.C (alpha m))

-- `E = -α p₁ r`, so that `p r = (1 - X / α) E`.
private noncomputable def ePol (m : ℕ) : Polynomial ℝ :=
  Polynomial.C (-alpha m) * p1Pol m * rPol m

private theorem eval_pPol {K : Type*} [CommRing K] [Algebra ℝ K] (m : ℕ) (x : K) :
    (pPol m).aeval x = ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x := by
  simp [pPol, map_sum, map_ofNat]

private theorem eval_rPol {K : Type*} [CommRing K] [Algebra ℝ K] (m : ℕ) (x : K) :
    (rPol m).aeval x = ∑ k ∈ Finset.range (m + 2), x ^ k := by
  simp [rPol, map_sum]

private theorem pPol_eq (m : ℕ) :
    pPol m = (Polynomial.X - Polynomial.C (alpha m)) * p1Pol m := by
  rw [p1Pol, eq_comm, Polynomial.mul_divByMonic_eq_iff_isRoot, Polynomial.IsRoot,
    ← Polynomial.coe_aeval_eq_eval, eval_pPol]
  exact alpha_root m

private theorem pPol_mul_rPol (m : ℕ) :
    pPol m * rPol m = (1 - Polynomial.C (alpha m)⁻¹ * Polynomial.X) * ePol m := by
  have hα := (alpha_pos m).ne'
  rw [pPol_eq, ePol]
  have h : Polynomial.C (alpha m)⁻¹ * Polynomial.C (alpha m) = (1 : Polynomial ℝ) := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hα, Polynomial.C_1]
  simp only [Polynomial.C_neg]
  linear_combination (-(Polynomial.X * p1Pol m * rPol m)) * h

private theorem eval_ePol_zero (m : ℕ) : (ePol m).eval 0 = 1 := by
  have h := congrArg (Polynomial.eval 0) (pPol_mul_rPol m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, mul_zero, sub_zero, one_mul] at h
  rw [← h, ← Polynomial.coe_aeval_eq_eval, eval_pPol, eval_rPol]
  rw [Finset.sum_range_succ']
  simp

-- `(1 - α) p₁(α) = -4 (1 - 2α) - (m + 2) α^(m + 1)`.
private theorem p1Pol_eval_alpha (m : ℕ) :
    (1 - alpha m) * (p1Pol m).eval (alpha m) =
      -4 * (1 - 2 * alpha m) - (m + 2) * alpha m ^ (m + 1) := by
  have hid : (1 - Polynomial.X) * ((Polynomial.X - Polynomial.C (alpha m)) * p1Pol m) =
      (1 - 2 * Polynomial.X) ^ 2 - (Polynomial.X : Polynomial ℝ) ^ (m + 2) := by
    rw [← pPol_eq, pPol]
    exact one_sub_mul_p m _
  have h := congrArg (fun q => (Polynomial.derivative q).eval (alpha m)) hid
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_pow,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.derivative_ofNat, Polynomial.eval_zero] at h
  push_cast at h
  linear_combination h

private theorem p1Pol_eval_alpha_ne (m : ℕ) : (p1Pol m).eval (alpha m) ≠ 0 := by
  have h := p1Pol_eval_alpha m
  have hα := alpha_pos m
  have hα2 := alpha_lt_half m
  intro h0
  rw [h0, mul_zero] at h
  have : 0 < alpha m ^ (m + 1) := by positivity
  nlinarith

-- `E(α) = 4α (1 - 2α) (2 + m - 2mα) / (1 - α)`.
private theorem eval_ePol_alpha (m : ℕ) :
    (ePol m).eval (alpha m) =
      4 * alpha m * (1 - 2 * alpha m) * (2 + m - 2 * m * alpha m) / (1 - alpha m) := by
  have hα := alpha_pos m
  have hα2 := alpha_lt_half m
  have hr : (rPol m).eval (alpha m) = 4 * alpha m := by
    rw [← Polynomial.coe_aeval_eq_eval, eval_rPol]
    linarith [alpha_root m]
  have h1 := p1Pol_eval_alpha m
  have hrel := alpha_rel m
  have hpow : alpha m ^ (m + 2) = alpha m * alpha m ^ (m + 1) := by ring
  have hne : 1 - alpha m ≠ 0 := by linarith
  rw [hpow] at hrel
  rw [ePol, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hr, eq_div_iff hne]
  linear_combination (-4 * alpha m ^ 2) * h1 + (-4 * alpha m * (m + 2)) * hrel

-- Every complex root of `E` has modulus greater than `α`.
private theorem alpha_lt_norm_of_root (m : ℕ) {z : ℂ}
    (hz : (ePol m).aeval z = 0) : alpha m < ‖z‖ := by
  have hα := alpha_pos m
  have hα2 := alpha_lt_half m
  rw [ePol, map_mul, map_mul, Polynomial.aeval_C, mul_eq_zero, mul_eq_zero] at hz
  rcases hz with (h | h) | h
  · simp only [Complex.coe_algebraMap, Complex.ofReal_eq_zero, neg_eq_zero] at h
    exact absurd h hα.ne'
  · by_contra hle
    replace hle := not_lt.mp hle
    have hp : (pPol m).aeval z = 0 := by
      rw [pPol_eq, map_mul, h, mul_zero]
    rw [eval_pPol] at hp
    have hzα := eq_alpha_of_root m hp hle
    rw [hzα, show (alpha m : ℂ) = algebraMap ℝ ℂ (alpha m) from rfl,
      Polynomial.aeval_algebraMap_apply] at h
    simp only [Complex.coe_algebraMap, Complex.ofReal_eq_zero,
      Polynomial.coe_aeval_eq_eval] at h
    exact p1Pol_eval_alpha_ne m h
  · rw [eval_rPol] at h
    have hg := geom_sum_mul z (m + 2)
    rw [h, zero_mul] at hg
    have h1 : z ^ (m + 2) = 1 := by linear_combination -hg
    have h2 : ‖z‖ ^ (m + 2) = 1 := by rw [← norm_pow, h1, norm_one]
    have h3 : ‖z‖ = 1 := by
      rcases (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp h2 with h3
      exact h3
    linarith

/-! ### Binomial series -/

-- `(1 + c X) ^ r`, the binomial series rescaled by `c`.
private noncomputable def bin {K : Type*} [Field K] [CharZero K] (r c : K) : K⟦X⟧ :=
  rescale c (binomialSeries K r)

private theorem coeff_bin {K : Type*} [Field K] [CharZero K] (r c : K) (k : ℕ) :
    coeff k (bin r c) = c ^ k * Ring.choose r k := by
  simp [bin, coeff_rescale]

private theorem bin_mul {K : Type*} [Field K] [CharZero K] (r s c : K) :
    bin r c * bin s c = bin (r + s) c := by
  simp only [bin, ← map_mul, binomialSeries_add]

private theorem bin_zero {K : Type*} [Field K] [CharZero K] (c : K) : bin 0 c = 1 := by
  simp [bin]

private theorem bin_one {K : Type*} [Field K] [CharZero K] (c : K) :
    bin 1 c = 1 + PowerSeries.C c * X := by
  have h := binomialSeries_nat (A := K) (R := K) 1
  simp only [Nat.cast_one, pow_one] at h
  simp [bin, h, rescale_X]

private theorem constantCoeff_bin {K : Type*} [Field K] [CharZero K] (r c : K) :
    constantCoeff (bin r c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bin]
  simp

private theorem choose_succ {K : Type*} [Field K] [CharZero K] (r : K) (n : ℕ) :
    Ring.choose r (n + 1) = Ring.choose r n * (r - n) / (n + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Nat.factorial_succ]
  simp only [smul_eq_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_one, pow_zero, nsmul_eq_mul, mul_one]
  push_cast
  field_simp

private theorem norm_choose_le (r : ℂ) (hr : ‖r‖ ≤ 1) (n : ℕ) : ‖Ring.choose r n‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ, norm_div, norm_mul]
    have h1 : ‖r - n‖ ≤ (n : ℝ) + 1 := by
      calc ‖r - n‖ ≤ ‖r‖ + ‖(n : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + n := by rw [Complex.norm_natCast]; linarith
        _ = n + 1 := by ring
    have h2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [h2, div_le_one (by positivity)]
    calc ‖Ring.choose r n‖ * ‖r - n‖ ≤ 1 * ((n : ℝ) + 1) :=
          mul_le_mul ih h1 (norm_nonneg _) zero_le_one
      _ = n + 1 := one_mul _

/-! ### Weighted summability of coefficients -/

-- `∑_k ‖f_k‖ ρ^k < ∞`.
private def Good {K : Type*} [RCLike K] (ρ : ℝ) (f : K⟦X⟧) : Prop :=
  Summable fun k => ‖coeff k f‖ * ρ ^ k

private theorem good_mul {K : Type*} [RCLike K] {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : K⟦X⟧}
    (hf : Good ρ f) (hg : Good ρ g) : Good ρ (f * g) := by
  have hn : ∀ (h : K⟦X⟧) (k : ℕ), ‖coeff k h * (ρ : K) ^ k‖ = ‖coeff k h‖ * ρ ^ k := by
    intro h k
    rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hρ]
  have hf' : Summable fun k => ‖coeff k f * (ρ : K) ^ k‖ := by
    simp only [hn]; exact hf
  have hg' : Summable fun k => ‖coeff k g * (ρ : K) ^ k‖ := by
    simp only [hn]; exact hg
  have := summable_norm_sum_mul_antidiagonal_of_summable_norm hf' hg'
  refine this.congr fun n => ?_
  rw [← hn, coeff_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [← hij, pow_add]
  ring

private theorem good_one {K : Type*} [RCLike K] (ρ : ℝ) : Good ρ (1 : K⟦X⟧) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro k hk
  rw [Finset.mem_singleton] at hk
  simp [coeff_one, hk]

private theorem good_prod {K : Type*} [RCLike K] {ρ : ℝ} (hρ : 0 ≤ ρ) (s : Multiset (K⟦X⟧))
    (hs : ∀ f ∈ s, Good ρ f) : Good ρ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using good_one ρ
  | cons f s ih =>
    rw [Multiset.prod_cons]
    exact good_mul hρ (hs f (Multiset.mem_cons_self f s))
      (ih fun g hg => hs g (Multiset.mem_cons_of_mem hg))

private theorem good_of_polynomial {K : Type*} [RCLike K] (ρ : ℝ) (p : Polynomial K) :
    Good ρ (p : K⟦X⟧) := by
  apply summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1))
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

private theorem good_bin {ρ : ℝ} (hρ : 0 ≤ ρ) {r z : ℂ} (hr : ‖r‖ ≤ 1) (hz : ρ < ‖z‖) :
    Good ρ (bin r (-z⁻¹)) := by
  have hz0 : 0 < ‖z‖ := hρ.trans_lt hz
  have hq : ρ / ‖z‖ < 1 := (div_lt_one hz0).mpr hz
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (by positivity) hq)
  rw [coeff_bin, norm_mul, norm_pow, norm_neg, norm_inv, div_pow]
  have := norm_choose_le r hr k
  calc ‖z‖⁻¹ ^ k * ‖Ring.choose r k‖ * ρ ^ k ≤ ‖z‖⁻¹ ^ k * 1 * ρ ^ k := by gcongr
    _ = ρ ^ k / ‖z‖ ^ k := by rw [inv_pow]; ring

/-! ### The square root of `E` -/

-- `E` over `ℂ`.
private noncomputable def eC (m : ℕ) : Polynomial ℂ :=
  (ePol m).map (algebraMap ℝ ℂ)

private theorem eval_eC_zero (m : ℕ) : (eC m).eval 0 = 1 := by
  rw [eC, Polynomial.eval_map, ← Polynomial.aeval_def, show (0 : ℂ) = algebraMap ℝ ℂ 0 from
    (map_zero _).symm, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
    eval_ePol_zero, map_one]

private theorem eC_ne_zero (m : ℕ) : eC m ≠ 0 := by
  intro h
  have := eval_eC_zero m
  rw [h, Polynomial.eval_zero] at this
  exact zero_ne_one this

private theorem alpha_lt_norm_of_mem_roots (m : ℕ) {z : ℂ} (hz : z ∈ (eC m).roots) :
    alpha m < ‖z‖ := by
  rw [Polynomial.mem_roots (eC_ne_zero m), Polynomial.IsRoot, eC, Polynomial.eval_map,
    ← Polynomial.aeval_def] at hz
  exact alpha_lt_norm_of_root m hz

private theorem ne_zero_of_mem_roots (m : ℕ) {z : ℂ} (hz : z ∈ (eC m).roots) : z ≠ 0 := by
  have := alpha_lt_norm_of_mem_roots m hz
  intro h
  rw [h, norm_zero] at this
  exact absurd this (not_lt.mpr (alpha_pos m).le)

-- `E = ∏_z (1 - X / z)` over the complex roots `z` of `E`.
private theorem eC_eq_prod (m : ℕ) :
    eC m = ((eC m).roots.map fun z => 1 - Polynomial.C z⁻¹ * Polynomial.X).prod := by
  set P := eC m with hP
  have hroots : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have h0 : P.leadingCoeff * (P.roots.map fun z => -z).prod = 1 := by
    have := congrArg (Polynomial.eval 0) hfac
    rw [eval_eC_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at this
    simpa [Function.comp] using this
  have hmap : (P.roots.map fun z => 1 - Polynomial.C z⁻¹ * Polynomial.X) =
      P.roots.map fun z => Polynomial.C (-z⁻¹) * (Polynomial.X - Polynomial.C z) := by
    refine Multiset.map_congr rfl fun z hz => ?_
    have hz0 := ne_zero_of_mem_roots m hz
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hz0, Polynomial.C_neg,
      Polynomial.C_neg, Polynomial.C_1]
    ring
  rw [hmap, Multiset.prod_map_mul]
  have hC : (P.roots.map fun z => Polynomial.C (-z⁻¹)).prod =
      Polynomial.C (P.roots.map fun z => -z⁻¹).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [hC]
  have hlc : (P.roots.map fun z => -z⁻¹).prod = P.leadingCoeff := by
    have hinv : (P.roots.map fun z => -z⁻¹) = P.roots.map fun z => (-z)⁻¹ := by
      refine Multiset.map_congr rfl fun z _ => ?_
      rw [inv_neg]
    rw [hinv, Multiset.prod_map_inv]
    exact (eq_inv_of_mul_eq_one_left h0).symm
  rw [hlc]
  exact hfac.symm

private theorem coe_map_poly {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : Polynomial R) : PowerSeries.map f (p : R⟦X⟧) = ((p.map f : Polynomial S) : S⟦X⟧) := by
  ext n
  simp [Polynomial.coeff_coe]

-- `F = ∏_z (1 - X / z)^(1/2)` and `Fi = ∏_z (1 - X / z)^(-1/2)`.
private noncomputable def fC (m : ℕ) : ℂ⟦X⟧ :=
  ((eC m).roots.map fun z => bin (1 / 2 : ℂ) (-z⁻¹)).prod

private noncomputable def fiC (m : ℕ) : ℂ⟦X⟧ :=
  ((eC m).roots.map fun z => bin (-1 / 2 : ℂ) (-z⁻¹)).prod

private theorem fC_sq (m : ℕ) : fC m ^ 2 = ((eC m : Polynomial ℂ) : ℂ⟦X⟧) := by
  rw [fC, ← Multiset.prod_map_pow]
  conv_rhs => rw [eC_eq_prod, ← Polynomial.coeToPowerSeries.ringHom_apply]
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [sq, bin_mul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, bin_one]
  simp only [Function.comp, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, map_neg]
  ring

private theorem fC_mul_fiC (m : ℕ) : fC m * fiC m = 1 := by
  rw [fC, fiC, ← Multiset.prod_map_mul]
  have : ∀ z ∈ (eC m).roots, bin (1 / 2 : ℂ) (-z⁻¹) * bin (-1 / 2 : ℂ) (-z⁻¹) = 1 := by
    intro z _
    rw [bin_mul, show (1 / 2 : ℂ) + -1 / 2 = 0 by norm_num, bin_zero]
  rw [Multiset.map_congr rfl this, Multiset.prod_map_one]

private theorem constantCoeff_fC (m : ℕ) : constantCoeff (fC m) = 1 := by
  rw [fC, map_multiset_prod, Multiset.map_map]
  simp [Function.comp, constantCoeff_bin]

-- A radius `ρ > α` below the moduli of all complex roots of `E`.
private theorem exists_radius (m : ℕ) :
    ∃ ρ : ℝ, alpha m < ρ ∧ ∀ z ∈ (eC m).roots, ρ < ‖z‖ := by
  classical
  set T : Finset ℝ := insert (alpha m + 1) ((eC m).roots.toFinset.image fun z => ‖z‖) with hT
  have hTne : T.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hTα : ∀ x ∈ T, alpha m < x := by
    intro x hx
    rw [hT, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨z, hz, rfl⟩
    · linarith
    · exact alpha_lt_norm_of_mem_roots m (Multiset.mem_toFinset.mp hz)
  set μ := T.min' hTne with hμ
  have hμα : alpha m < μ := hTα μ (Finset.min'_mem T hTne)
  refine ⟨(alpha m + μ) / 2, by linarith, fun z hz => ?_⟩
  have : μ ≤ ‖z‖ := Finset.min'_le T _ (by
    rw [hT, Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩)
  linarith

private theorem good_fC (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ z ∈ (eC m).roots, ρ < ‖z‖) :
    Good ρ (fC m) := by
  refine good_prod hρ _ fun f hf => ?_
  rw [Multiset.mem_map] at hf
  obtain ⟨z, hz, rfl⟩ := hf
  exact good_bin hρ (by norm_num) (h z hz)

private theorem good_fiC (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ z ∈ (eC m).roots, ρ < ‖z‖) :
    Good ρ (fiC m) := by
  refine good_prod hρ _ fun f hf => ?_
  rw [Multiset.mem_map] at hf
  obtain ⟨z, hz, rfl⟩ := hf
  exact good_bin hρ (by norm_num) (h z hz)

/-! ### The square roots `(1 - X / α)^(± 1/2)` and `A = √E` over `ℝ` -/

private noncomputable def dS (m : ℕ) : ℝ⟦X⟧ :=
  bin (1 / 2 : ℝ) (-(alpha m)⁻¹)

private noncomputable def cS (m : ℕ) : ℝ⟦X⟧ :=
  bin (-1 / 2 : ℝ) (-(alpha m)⁻¹)

private theorem cS_mul_dS (m : ℕ) : cS m * dS m = 1 := by
  rw [cS, dS, bin_mul, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, bin_zero]

private theorem dS_sq (m : ℕ) : dS m ^ 2 = 1 - PowerSeries.C (alpha m)⁻¹ * X := by
  rw [dS, sq, bin_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, bin_one, map_neg]
  ring

-- `A = Y (1 - X / α)^(-1/2)`, so that `A (1 - X / α)^(1/2) = Y` and `A² = E`.
private noncomputable def aS (m : ℕ) : ℝ⟦X⟧ :=
  yS m * cS m

private theorem aS_mul_dS (m : ℕ) : aS m * dS m = yS m := by
  rw [aS, mul_assoc, cS_mul_dS, mul_one]

private theorem qS_sub (m : ℕ) : qS m - 2 * X = ((pPol m : Polynomial ℝ) : ℝ⟦X⟧) := by
  rw [qS_eq, pPol, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_sub, map_sum, map_mul, map_pow, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  ring

private theorem qS_add (m : ℕ) : qS m + 2 * X = ((rPol m : Polynomial ℝ) : ℝ⟦X⟧) := by
  rw [qS_eq, rPol]
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]
  ring

private theorem aS_sq (m : ℕ) : aS m ^ 2 = ((ePol m : Polynomial ℝ) : ℝ⟦X⟧) := by
  have h1 : yS m ^ 2 = (pPol m : ℝ⟦X⟧) * (rPol m : ℝ⟦X⟧) := by
    rw [yS_sq, ← qS_sub, ← qS_add]
    ring
  have h2 : (pPol m : ℝ⟦X⟧) * (rPol m : ℝ⟦X⟧) =
      (1 - PowerSeries.C (alpha m)⁻¹ * X) * (ePol m : ℝ⟦X⟧) := by
    have := congrArg (fun p : Polynomial ℝ => (p : ℝ⟦X⟧)) (pPol_mul_rPol m)
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X] using this
  rw [aS, mul_pow, h1, h2, ← dS_sq]
  calc dS m ^ 2 * (ePol m : ℝ⟦X⟧) * cS m ^ 2 = (cS m * dS m) ^ 2 * (ePol m : ℝ⟦X⟧) := by ring
    _ = _ := by rw [cS_mul_dS, one_pow, one_mul]

private theorem constantCoeff_aS (m : ℕ) : constantCoeff (aS m) = 1 := by
  rw [aS, map_mul, cS, constantCoeff_bin, mul_one, yS, qS]
  simp

private theorem eq_of_sq_eq {G H : ℂ⟦X⟧} (h : G ^ 2 = H ^ 2) (hG : constantCoeff G = 1)
    (hH : constantCoeff H = 1) : G = H := by
  have h2 : (G - H) * (G + H) = 0 := by linear_combination h
  have h3 : G + H ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    rw [map_add, hG, hH, map_zero] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right h3)

private noncomputable def toC : ℝ⟦X⟧ →+* ℂ⟦X⟧ :=
  PowerSeries.map (algebraMap ℝ ℂ)

private theorem toC_aS (m : ℕ) : toC (aS m) = fC m := by
  refine eq_of_sq_eq ?_ ?_ (constantCoeff_fC m)
  · rw [fC_sq, ← map_pow, aS_sq, toC, coe_map_poly]
    rfl
  · rw [toC, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_aS, map_one]

-- `A⁻¹`.
private noncomputable def aiS (m : ℕ) : ℝ⟦X⟧ :=
  (aS m)⁻¹

private theorem aS_mul_aiS (m : ℕ) : aS m * aiS m = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_aS]; exact one_ne_zero)

private theorem toC_aiS (m : ℕ) : toC (aiS m) = fiC m := by
  have h1 : toC (aS m) * toC (aiS m) = 1 := by rw [← map_mul, aS_mul_aiS, map_one]
  rw [toC_aS] at h1
  calc toC (aiS m) = (fiC m * fC m) * toC (aiS m) := by
        rw [mul_comm (fiC m), fC_mul_fiC, one_mul]
    _ = fiC m := by rw [mul_assoc, h1, mul_one]

private theorem good_of_toC {ρ : ℝ} {f : ℝ⟦X⟧} (h : Good ρ (toC f)) : Good ρ f := by
  refine (show Summable _ from h).congr fun k => ?_
  rw [toC, coeff_map, Complex.coe_algebraMap, Complex.norm_real]

private theorem good_mono {K : Type*} [RCLike K] {ρ σ : ℝ} (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ)
    {f : K⟦X⟧} (h : Good ρ f) : Good σ f :=
  Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ hσρ k) (norm_nonneg _)) h

-- The radius of convergence of a real series with `∑_k |f_k| ρ^k < ∞` is at least `ρ`.
private theorem le_radius_of_good {ρ : NNReal} {f : ℝ⟦X⟧} (h : Good (ρ : ℝ) f) :
    (ρ : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ fun k => coeff k f).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound _ (∑' k, ‖coeff k f‖ * (ρ : ℝ) ^ k)
    fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_norm_eq_mul, ContinuousMultilinearMap.norm_mkPiAlgebraFin,
    mul_one]
  exact (show Summable _ from h).le_tsum n fun j _ => by positivity

-- The value at `x` of the product of two series that converge absolutely at `x`.
private theorem ofScalarsSum_mul {x : ℝ} (hx : 0 ≤ x) {f g : ℝ⟦X⟧} (hf : Good x f)
    (hg : Good x g) :
    FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => coeff k (f * g)) x =
      FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => coeff k f) x *
        FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => coeff k g) x := by
  simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]
  have hn : ∀ (h : ℝ⟦X⟧) (k : ℕ), ‖coeff k h * x ^ k‖ = ‖coeff k h‖ * x ^ k := by
    intro h k
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx]
  have hf' : Summable fun k => ‖coeff k f * x ^ k‖ := by simp only [hn]; exact hf
  have hg' : Summable fun k => ‖coeff k g * x ^ k‖ := by simp only [hn]; exact hg
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg']
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [← hij, pow_add]
  ring

private theorem ofScalarsSum_poly (x : ℝ) (p : Polynomial ℝ) :
    FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => coeff k (p : ℝ⟦X⟧)) x = p.eval x := by
  simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul, Polynomial.coeff_coe]
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)), Polynomial.eval_eq_sum_range]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-! ### The coefficients of `(1 - X / α)^(± 1/2)` -/

private theorem choose_half_ne (k : ℕ) : Ring.choose (1 / 2 : ℝ) k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [choose_succ]
    have h : (1 / 2 : ℝ) - k ≠ 0 := by
      intro h
      have h2 : ((2 * k : ℕ) : ℝ) = 1 := by push_cast; linarith
      norm_cast at h2
      omega
    exact div_ne_zero (mul_ne_zero ih h) (by positivity)

private theorem choose_neg_half (k : ℕ) :
    Ring.choose (-1 / 2 : ℝ) k = (1 - 2 * k) * Ring.choose (1 / 2 : ℝ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [choose_succ, choose_succ (1 / 2 : ℝ), ih]
    push_cast
    ring

private theorem coeff_dS (m k : ℕ) :
    coeff k (dS m) = (-(alpha m)⁻¹) ^ k * Ring.choose (1 / 2 : ℝ) k :=
  coeff_bin _ _ k

private theorem coeff_cS (m k : ℕ) : coeff k (cS m) = (1 - 2 * k) * coeff k (dS m) := by
  rw [cS, coeff_bin, coeff_dS, choose_neg_half]
  ring

private theorem coeff_dS_ne (m k : ℕ) : coeff k (dS m) ≠ 0 := by
  rw [coeff_dS]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (alpha_pos m).ne')))
    (choose_half_ne k)

private theorem one_sub_two_mul_ne (k : ℕ) : (1 : ℝ) - 2 * k ≠ 0 := by
  intro h
  have h2 : ((2 * k : ℕ) : ℝ) = 1 := by push_cast; linarith
  norm_cast at h2
  omega

private theorem coeff_cS_ne (m k : ℕ) : coeff k (cS m) ≠ 0 := by
  rw [coeff_cS]
  exact mul_ne_zero (one_sub_two_mul_ne k) (coeff_dS_ne m k)

private theorem coeff_dS_succ (m k : ℕ) :
    coeff (k + 1) (dS m) =
      coeff k (dS m) * (-(alpha m)⁻¹) * ((1 / 2 : ℝ) - k) / (k + 1) := by
  rw [coeff_dS, coeff_dS, choose_succ, pow_succ]
  ring

private theorem coeff_cS_succ (m k : ℕ) :
    coeff (k + 1) (cS m) =
      coeff k (cS m) * (-(alpha m)⁻¹) * ((-1 / 2 : ℝ) - k) / (k + 1) := by
  rw [cS, coeff_bin, coeff_bin, choose_succ, pow_succ]
  ring

private theorem dS_ratio (m : ℕ) :
    Tendsto (fun n => coeff (n - 1) (dS m) / coeff n (dS m)) atTop (𝓝 (alpha m)) := by
  have hα := (alpha_pos m).ne'
  have hlim := (tendsto_natCast_div_add_atTop (-3 / 2 : ℝ)).const_mul (alpha m)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, coeff_dS_succ]
  have hd := coeff_dS_ne m k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk' : (1 / 2 : ℝ) - k ≠ 0 := by linarith
  have hk3 : (k : ℝ) + 1 ≠ 0 := by linarith
  have e1 : (k : ℝ) + 1 + -3 / 2 = -((1 / 2 : ℝ) - k) := by ring
  push_cast
  rw [e1, div_div_eq_mul_div, mul_div_assoc]
  field_simp

private theorem cS_ratio (m : ℕ) :
    Tendsto (fun n => coeff (n - 1) (cS m) / coeff n (cS m)) atTop (𝓝 (alpha m)) := by
  have hα := (alpha_pos m).ne'
  have hlim := (tendsto_natCast_div_add_atTop (-1 / 2 : ℝ)).const_mul (alpha m)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, coeff_cS_succ]
  have hd := coeff_cS_ne m k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk' : (-1 / 2 : ℝ) - k ≠ 0 := by linarith
  have hk3 : (k : ℝ) + 1 ≠ 0 := by linarith
  have e1 : (k : ℝ) + 1 + -1 / 2 = -((-1 / 2 : ℝ) - k) := by ring
  push_cast
  rw [e1, div_div_eq_mul_div, mul_div_assoc]
  field_simp

/-! ### Values at `α` and the two asymptotic equivalences -/

private theorem mk_coeff' (f : ℝ⟦X⟧) : mk (fun k => coeff k f) = f := by
  ext
  simp

-- `A(α)` and `A⁻¹(α)`.
private noncomputable def aVal (m : ℕ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => coeff k (aS m)) (alpha m)

private noncomputable def aiVal (m : ℕ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => coeff k (aiS m)) (alpha m)

private theorem good_aS (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ z ∈ (eC m).roots, ρ < ‖z‖) :
    Good ρ (aS m) :=
  good_of_toC (by rw [toC_aS]; exact good_fC m hρ0 hρ)

private theorem good_aiS (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ z ∈ (eC m).roots, ρ < ‖z‖) :
    Good ρ (aiS m) :=
  good_of_toC (by rw [toC_aiS]; exact good_fiC m hρ0 hρ)

private theorem aVal_sq (m : ℕ) {ρ : ℝ} (hαρ : alpha m < ρ)
    (hρ : ∀ z ∈ (eC m).roots, ρ < ‖z‖) : aVal m * aVal m = (ePol m).eval (alpha m) := by
  have hα := (alpha_pos m).le
  have hA := good_mono hα hαρ.le (good_aS m (hα.trans hαρ.le) hρ)
  rw [aVal, ← ofScalarsSum_mul hα hA hA, ← sq, aS_sq, ofScalarsSum_poly]

private theorem aVal_mul_aiVal (m : ℕ) {ρ : ℝ} (hαρ : alpha m < ρ)
    (hρ : ∀ z ∈ (eC m).roots, ρ < ‖z‖) : aVal m * aiVal m = 1 := by
  have hα := (alpha_pos m).le
  have hA := good_mono hα hαρ.le (good_aS m (hα.trans hαρ.le) hρ)
  have hAi := good_mono hα hαρ.le (good_aiS m (hα.trans hαρ.le) hρ)
  rw [aVal, aiVal, ← ofScalarsSum_mul hα hA hAi, aS_mul_aiS, ← Polynomial.coe_one,
    ofScalarsSum_poly, Polynomial.eval_one]

private theorem lt_radius {f : ℝ⟦X⟧} {α ρ : ℝ} (hα : 0 ≤ α) (hαρ : α < ρ) (h : Good ρ f) :
    ENNReal.ofNNReal ⟨α, hα⟩ <
      (FormalMultilinearSeries.ofScalars ℝ fun k => coeff k f).radius :=
  lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show (⟨α, hα⟩ : NNReal) < ⟨ρ, hα.trans hαρ.le⟩ from
    hαρ)) (le_radius_of_good (ρ := ⟨ρ, hα.trans hαρ.le⟩) h)

open MathlibExt.Analysis.Asymptotics.BenderProductCoefficient in
private theorem yS_equiv (m : ℕ) {ρ : ℝ} (hαρ : alpha m < ρ)
    (hρ : ∀ z ∈ (eC m).roots, ρ < ‖z‖) :
    Asymptotics.IsEquivalent atTop (fun n => coeff n (yS m))
      (fun n => aVal m * coeff n (dS m)) := by
  have hα := (alpha_pos m).le
  have hA := good_aS m (hα.trans hαρ.le) hρ
  have hne : aVal m ≠ 0 := by
    intro h
    have := aVal_mul_aiVal m hαρ hρ
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have := bender_product_coefficient_asymptotic_general (fun k => coeff k (aS m))
    (fun k => coeff k (dS m)) _ ⟨alpha m, hα⟩ rfl (lt_radius hα hαρ hA)
    (Eventually.of_forall fun n => coeff_dS_ne m n) (dS_ratio m) hne
  rwa [mk_coeff', mk_coeff', aS_mul_dS] at this

-- `q` and `(1 - X²)((1 - X) q - 2X²)` as polynomials.
private noncomputable def qPol (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 2), Polynomial.X ^ k - 2 * Polynomial.X

private theorem coe_qPol (m : ℕ) : ((qPol m : Polynomial ℝ) : ℝ⟦X⟧) = qS m := by
  rw [qS_eq, qPol, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_sub, map_sum, map_mul, map_pow, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private noncomputable def gPol (m : ℕ) : Polynomial ℝ :=
  (1 - Polynomial.X ^ 2) * ((1 - Polynomial.X) * qPol m - 2 * Polynomial.X ^ 2)

private theorem coe_gPol (m : ℕ) :
    ((gPol m : Polynomial ℝ) : ℝ⟦X⟧) = (1 - X ^ 2) * ((1 - X) * qS m - 2 * X ^ 2) := by
  rw [gPol, ← coe_qPol, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_sub, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private theorem eval_gPol (m : ℕ) :
    (gPol m).eval (alpha m) = (1 - alpha m ^ 2) * (2 * alpha m * (1 - 2 * alpha m)) := by
  have hq : (qPol m).eval (alpha m) = 2 * alpha m := by
    simp only [qPol, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_ofNat]
    linarith [alpha_root m]
  simp only [gPol, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, hq]
  ring

-- `G = (1 - X²)((1 - X) q - 2X²) A⁻¹`.
private noncomputable def gS (m : ℕ) : ℝ⟦X⟧ :=
  (gPol m : ℝ⟦X⟧) * aiS m

-- `2 X² N = G (1 - X / α)^(-1/2) - (1 - X²)(1 - X)`.
private theorem two_X_sq_sN (m : ℕ) :
    X ^ 2 * (PowerSeries.C (2 : ℝ) * sN m) = gS m * cS m - (1 - X ^ 2) * (1 - X) := by
  have h1 := sN_mul_yS m
  have h2 : yS m = qS m - 2 * X ^ 2 * sS m := rfl
  have h3 : yS m * (cS m * aiS m) = 1 := by rw [← mul_assoc, ← aS, aS_mul_aiS]
  rw [gS, coe_gPol, map_ofNat]
  linear_combination (2 * X ^ 2 * (cS m * aiS m)) * h1 +
    (cS m * aiS m * (1 - X ^ 2) * (1 - X)) * h2 -
    (2 * X ^ 2 * sN m + (1 - X ^ 2) * (1 - X)) * h3

private theorem two_mul_total (m n : ℕ) (hn : 2 ≤ n) :
    2 * total m n stackCount = coeff (n + 2) (gS m * cS m) := by
  have h := congrArg (coeff (n + 2)) (two_X_sq_sN m)
  rw [coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel, coeff_C_mul, map_sub] at h
  have h0 : coeff (n + 2) ((1 - X ^ 2) * (1 - X) : ℝ⟦X⟧) = 0 := by
    have : ((1 - X ^ 2) * (1 - X) : ℝ⟦X⟧) = 1 - X - X ^ 2 + X ^ 3 := by ring
    rw [this]
    simp only [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> first | contradiction | omega | ring
  rw [h0, sub_zero, sN, coeff_mk] at h
  exact h

private theorem S_eq_coeff_yS (m n : ℕ) (hn : m ≤ n) : S m n = -coeff (n + 2) (yS m) / 2 := by
  have hq : coeff (n + 2) (qS m) = 0 := by
    rw [qS_eq, map_sub, map_sum,
      show (2 * X : ℝ⟦X⟧) = PowerSeries.C (2 : ℝ) * X by rw [map_ofNat], coeff_C_mul, coeff_X,
      ite_eq_right (by omega), mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [coeff_X_pow, ite_eq_right (by omega)]
  have h2 : (2 * X ^ 2 * sS m : ℝ⟦X⟧) = X ^ 2 * (PowerSeries.C (2 : ℝ) * sS m) := by
    rw [map_ofNat]
    ring
  rw [yS, map_sub, hq, h2, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel,
    coeff_C_mul, sS, coeff_mk, S_eq_Sv]
  ring

open MathlibExt.Analysis.Asymptotics.BenderProductCoefficient in
private theorem gS_equiv (m : ℕ) {ρ : ℝ} (hαρ : alpha m < ρ)
    (hρ : ∀ z ∈ (eC m).roots, ρ < ‖z‖) (hG : FormalMultilinearSeries.ofScalarsSum (E := ℝ)
      (fun k => coeff k (gS m)) (alpha m) ≠ 0) :
    Asymptotics.IsEquivalent atTop (fun n => coeff n (gS m * cS m))
      (fun n => FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => coeff k (gS m))
        (alpha m) * coeff n (cS m)) := by
  have hα := (alpha_pos m).le
  have hρ0 := hα.trans hαρ.le
  have hg : Good ρ (gS m) := good_mul hρ0 (good_of_polynomial ρ _) (good_aiS m hρ0 hρ)
  have := bender_product_coefficient_asymptotic_general (fun k => coeff k (gS m))
    (fun k => coeff k (cS m)) _ ⟨alpha m, hα⟩ rfl (lt_radius hα hαρ hg)
    (Eventually.of_forall fun n => coeff_cS_ne m n) (cS_ratio m) hG
  rwa [mk_coeff', mk_coeff'] at this

end Domains.Biology.ComputationalBiology.RNASecondaryStructureStacks

namespace WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted

open Filter Topology PowerSeries
open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics (S total S_pos)
open Domains.Biology.ComputationalBiology.RNASecondaryStructureStacks

/-- **Average number of stacks** (Hofacker, Schuster and Stadler 1998, Theorem 4.19): for every
minimum hairpin size `m`, `(N_n / S_n) / n → (1 - α)²(1 + α) / (2 + m - 2mα)`.

Source: Hofacker, Schuster and Stadler (1998), Theorem 4.19. -/
theorem tendsto_stacks (m : ℕ) :
    Tendsto (fun n : ℕ => total m n stackCount / S m n / n) atTop
      (𝓝 ((1 - alpha m) ^ 2 * (1 + alpha m) / (2 + m - 2 * m * alpha m))) := by
  obtain ⟨ρ, hαρ, hρ⟩ := exists_radius m
  have hα := alpha_pos m
  have hα2 := alpha_lt_half m
  have hρ0 : 0 ≤ ρ := hα.le.trans hαρ.le
  have hAAi := aVal_mul_aiVal m hαρ hρ
  have hAA := aVal_sq m hαρ hρ
  have hA0 : aVal m ≠ 0 := fun h => by
    rw [h, zero_mul] at hAAi
    exact zero_ne_one hAAi
  have hAi : aiVal m = (aVal m)⁻¹ := eq_inv_of_mul_eq_one_right hAAi
  set Gα := FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun k => coeff k (gS m)) (alpha m)
    with hGα
  have hG : Gα = (gPol m).eval (alpha m) * aiVal m := by
    rw [hGα, gS, ofScalarsSum_mul hα.le (good_of_polynomial _ _)
      (good_mono hα.le hαρ.le (good_aiS m hρ0 hρ)), ofScalarsSum_poly]
    rfl
  have h1 : (1 : ℝ) - alpha m ≠ 0 := by linarith
  have h2 : (1 : ℝ) - 2 * alpha m ≠ 0 := by linarith
  have h3 : (2 + m - 2 * m * alpha m : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ m * (1 - 2 * alpha m) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
    nlinarith
  have hg0 : (gPol m).eval (alpha m) ≠ 0 := by
    rw [eval_gPol]
    have : 0 < 1 - alpha m ^ 2 := by nlinarith
    have : 0 < 1 - 2 * alpha m := by linarith
    positivity
  have hG0 : Gα ≠ 0 := by
    rw [hG, hAi]
    exact mul_ne_zero hg0 (inv_ne_zero hA0)
  have e1 := yS_equiv m hαρ hρ
  have e2 := gS_equiv m hαρ hρ hG0
  have t1 : Tendsto (fun n : ℕ => coeff (n + 2) (yS m) / (aVal m * coeff (n + 2) (dS m)))
      atTop (𝓝 1) :=
    ((Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n => mul_ne_zero hA0 (coeff_dS_ne m n))).mp e1).comp
        (tendsto_add_atTop_nat 2)
  have t2 : Tendsto (fun n : ℕ => coeff (n + 2) (gS m * cS m) / (Gα * coeff (n + 2) (cS m)))
      atTop (𝓝 1) :=
    ((Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n => mul_ne_zero hG0 (coeff_cS_ne m n))).mp e2).comp
        (tendsto_add_atTop_nat 2)
  have t3 : Tendsto (fun n : ℕ => coeff (n + 2) (cS m) / (n * coeff (n + 2) (dS m))) atTop
      (𝓝 (-2)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (-3 : ℝ)).const_add (-2)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [coeff_cS]
    have hd := coeff_dS_ne m (n + 2)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    field_simp
    ring
  have hlim := ((t2.mul (t1.inv₀ one_ne_zero)).mul t3).const_mul (-(Gα / aVal m))
  have hval : -(Gα / aVal m) * (1 * 1⁻¹ * (-2)) =
      (1 - alpha m) ^ 2 * (1 + alpha m) / (2 + m - 2 * m * alpha m) := by
    rw [hG, hAi]
    have hE : aVal m * aVal m =
        4 * alpha m * (1 - 2 * alpha m) * (2 + m - 2 * m * alpha m) / (1 - alpha m) := by
      rw [hAA, eval_ePol_alpha]
    have e : -((gPol m).eval (alpha m) * (aVal m)⁻¹ / aVal m) * (1 * 1⁻¹ * (-2)) =
        2 * (gPol m).eval (alpha m) / (aVal m * aVal m) := by
      field_simp
    rw [e, hE, eval_gPol]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 m), eventually_ge_atTop 1] with n hn hn1
  have hT := two_mul_total m n (le_of_max_le_left hn)
  have hS := S_eq_coeff_yS m n (le_of_max_le_right hn)
  have hSpos := S_pos m n
  have hv : coeff (n + 2) (yS m) = -2 * S m n := by linarith
  have hd := coeff_dS_ne m (n + 2)
  have hc := coeff_cS_ne m (n + 2)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← hT, hv]
  field_simp

end WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted
