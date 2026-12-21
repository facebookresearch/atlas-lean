/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.SymmetricConvergentDenParity
import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceHalfOneAddSqrtPeriodicCFObstructionCountOfOdd

/-!
# Unrealizable parity patterns for square roots with odd period length

For odd `l ≥ 3`, the parity criterion and the midpoint splitting formula reduce
unrealizability to a zero sum of consecutive denominator parities. Counting the
three nonzero parity pairs gives the obstruction count.

Source: Jun Ho Lee, *Nonexistence of the Continued Fraction of a Quadratic Irrational
Number with a Given Sequence*, INTEGERS 26 (2026), Article A69, Theorem 3.
-/

namespace MetaMathlibExt

open scoped BigOperators

private def parityPair : (n : ℕ) → (Fin n → ZMod 2) → ZMod 2 × ZMod 2
  | 0, _ => (1, 0)
  | n + 1, v =>
    let p := parityPair n (Fin.init v)
    (v (Fin.last n) * p.1 + p.2, p.1)

private theorem parityPair_ne_zero (n : ℕ) (v : Fin n → ZMod 2) :
    ¬((parityPair n v).1 = 0 ∧ (parityPair n v).2 = 0) := by
  induction n with
  | zero => simp [parityPair]
  | succ n ih =>
    rintro ⟨hx, hy⟩
    apply ih (Fin.init v)
    change (parityPair n (Fin.init v)).1 = 0 at hy
    refine ⟨hy, ?_⟩
    simpa [parityPair, hy] using hx

private theorem parityPair_den_succ (n : ℕ) (v : Fin (n + 1) → ZMod 2) (a : ℕ → ℕ)
    (h : ∀ j : Fin (n + 1), (a ((j : ℕ) + 1) : ZMod 2) = v j) :
    parityPair (n + 1) v =
      ((convergentDen a (n + 1) : ZMod 2), (convergentDen a n : ZMod 2)) := by
  induction n with
  | zero => simpa [parityPair, convergentDen] using (h (Fin.last 0)).symm
  | succ n ih =>
    have hi := ih (Fin.init v) (fun j => h j.castSucc)
    change (v (Fin.last (n + 1)) * (parityPair (n + 1) (Fin.init v)).1 +
        (parityPair (n + 1) (Fin.init v)).2, (parityPair (n + 1) (Fin.init v)).1) = _
    rw [hi, ← h (Fin.last (n + 1)), convergentDen_add_two]
    simp

private theorem parityPair_den (n : ℕ) (hn : 0 < n) (v : Fin n → ZMod 2) (a : ℕ → ℕ)
    (h : ∀ j : Fin n, (a ((j : ℕ) + 1) : ZMod 2) = v j) :
    parityPair n v = ((convergentDen a n : ZMod 2), (convergentDen a (n - 1) : ZMod 2)) := by
  cases n with
  | zero => omega
  | succ n => simpa using parityPair_den_succ n v a h

private theorem sum_snoc (n : ℕ) (f : (Fin (n + 1) → ZMod 2) → ℤ) :
    ∑ v, f v = ∑ v : Fin n → ZMod 2, ∑ b : ZMod 2, f (Fin.snoc v b) := by
  rw [← (Fin.snocEquiv (fun _ => ZMod 2)).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply]
  rw [Finset.sum_comm]

private def obstructionSum (n : ℕ) : ℤ :=
  ∑ v : Fin n → ZMod 2, if (parityPair n v).1 + (parityPair n v).2 = 0 then 1 else 0

private def zeroFirstSum (n : ℕ) : ℤ :=
  ∑ v : Fin n → ZMod 2, if (parityPair n v).1 = 0 then 1 else 0

private theorem pair_step_sums (x y : ZMod 2) (h : ¬(x = 0 ∧ y = 0)) :
    (∑ b : ZMod 2, if b * x + y + x = 0 then (1 : ℤ) else 0) =
        1 - (if x = 0 then 1 else 0) ∧
      (∑ b : ZMod 2, if b * x + y = 0 then (1 : ℤ) else 0) =
        1 - (if x = 0 then 1 else 0) := by
  have hsum (f : ZMod 2 → ℤ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
  rw [hsum, hsum]
  fin_cases x <;> fin_cases y <;> simp_all +decide only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue]
  exact h ⟨rfl, rfl⟩

private theorem sums_step (n : ℕ) :
    obstructionSum (n + 1) = 2 ^ n - zeroFirstSum n ∧
      zeroFirstSum (n + 1) = 2 ^ n - zeroFirstSum n := by
  have h (v : Fin n → ZMod 2) :=
    pair_step_sums (parityPair n v).1 (parityPair n v).2 (parityPair_ne_zero n v)
  have ht : (∑ _v : Fin n → ZMod 2, (1 : ℤ)) = 2 ^ n := by simp
  constructor
  · unfold obstructionSum
    rw [sum_snoc]
    simp only [parityPair, Fin.init_snoc, Fin.snoc_last]
    simp_rw [(h _).1]
    rw [Finset.sum_sub_distrib, ht]
    rfl
  · unfold zeroFirstSum
    rw [sum_snoc]
    simp only [parityPair, Fin.init_snoc, Fin.snoc_last]
    simp_rw [(h _).2]
    rw [Finset.sum_sub_distrib, ht]

private theorem obstructionSum_formula (n : ℕ) :
    3 * obstructionSum n = 2 ^ n - (-1) ^ n ∧ obstructionSum n = zeroFirstSum n := by
  induction n with
  | zero => simp [obstructionSum, zeroFirstSum, parityPair]
  | succ n ih =>
    obtain ⟨ha, hz⟩ := sums_step n
    refine ⟨?_, ha.trans hz.symm⟩
    rw [ha, ← ih.2, pow_succ, pow_succ]
    linear_combination -ih.1

private theorem realizable_iff_pair (l : ℕ) (hl : Odd l) (hl3 : 3 ≤ l)
    (v : Fin (l / 2) → ZMod 2) (a : ℕ → ℕ)
    (hpos : ∀ i, 1 ≤ i → i < l → 0 < a i)
    (hsymm : ∀ i, 1 ≤ i → i < l → a i = a (l - i))
    (hmatch : ∀ j : Fin (l / 2), (a ((j : ℕ) + 1) : ZMod 2) = v j) :
    (∃ d a₀ : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) a₀ a l (2 * a₀)) ↔
      (parityPair (l / 2) v).1 + (parityPair (l / 2) v).2 ≠ 0 := by
  have hp := convergentDen_parity_of_odd l hl hl3 a hsymm
  have hc := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hp
  obtain ⟨m, hm⟩ := hl
  have hi : (l - 1) / 2 = l / 2 := by omega
  have hj : (l - 3) / 2 = l / 2 - 1 := by omega
  have hd := parityPair_den (l / 2) (by omega) v a hmatch
  rw [hi, hj, Nat.cast_add] at hc
  have he : (convergentDen a (l - 1) : ZMod 2) =
      (parityPair (l / 2) v).1 + (parityPair (l / 2) v).2 := by simpa [hd] using hc
  rw [sqrt_hasPeriodicCF_exists_iff_of_odd l ⟨m, hm⟩ a hpos hsymm,
    ← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff _ 2, he]

private theorem pattern_realizable_iff (l : ℕ) (hl : Odd l) (hl3 : 3 ≤ l)
    (v : Fin (l / 2) → ZMod 2) :
    (∃ a : ℕ → ℕ,
      (∀ i, 1 ≤ i → i < l → 0 < a i) ∧
      (∀ i, 1 ≤ i → i < l → a i = a (l - i)) ∧
      (∀ j : Fin (l / 2), (a ((j : ℕ) + 1) : ZMod 2) = v j) ∧
      ∃ d a₀ : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) a₀ a l (2 * a₀)) ↔
      (parityPair (l / 2) v).1 + (parityPair (l / 2) v).2 ≠ 0 := by
  constructor
  · rintro ⟨a, hp, hs, hv, hcf⟩
    exact (realizable_iff_pair l hl hl3 v a hp hs hv).mp hcf
  · intro hv
    let rep (i : ℕ) : ℕ := if h : i < l / 2 then (v ⟨i, h⟩).val + 2 else 2
    let a (i : ℕ) : ℕ := rep (min i (l - i) - 1)
    have hp (i : ℕ) : 0 < rep i := by dsimp [rep]; split <;> omega
    have hr (j : Fin (l / 2)) : (rep j : ZMod 2) = v j := by
      simp [rep, j.isLt, show (2 : ZMod 2) = 0 from rfl]
    have hs : ∀ i, 1 ≤ i → i < l → a i = a (l - i) := by
      intro i _ hi
      dsimp [a]
      rw [show l - (l - i) = i by omega, min_comm]
    have hm : ∀ j : Fin (l / 2), (a ((j : ℕ) + 1) : ZMod 2) = v j := by
      intro j
      obtain ⟨m, he⟩ := hl
      have hmin : min ((j : ℕ) + 1) (l - ((j : ℕ) + 1)) = (j : ℕ) + 1 :=
        Nat.min_eq_left (by omega)
      simpa only [a, hmin, Nat.add_sub_cancel] using hr j
    refine ⟨a, fun i _ _ => hp _, hs, hm, ?_⟩
    exact (realizable_iff_pair l hl hl3 v a (fun i _ _ => hp _) hs hm).mpr hv

@[expose] public section

/-- **Number of unrealizable parity patterns for $\sqrt{d}$, odd length.** Let $l \ge 3$ be odd.
Call a parity pattern $(v_1, \dots, v_{(l-1)/2}) \in (\mathbb{Z}/2)^{(l-1)/2}$ realizable if
there are positive integers $a_1, \dots, a_{l-1}$ with $a_i = a_{l-i}$ for $1 \le i \le l - 1$
and $a_j \equiv v_j \pmod 2$ for $1 \le j \le (l-1)/2$, a natural number $d$ that is not a
perfect square and a natural number $a_0$ with
$\sqrt{d} = [a_0; \overline{a_1, \dots, a_{l-1}, 2a_0}]$. If $A$ is the number of parity
patterns that are not realizable, then $3A = 2^{(l-1)/2} - (-1)^{(l-1)/2}$.

Writing $A_m$ for $A$ when $l = 2m + 1$, this gives $A_1 = A_2 = 1$ and
$A_m = A_{m-1} + 2A_{m-2}$ for $m \ge 3$.

Source: Jun Ho Lee, *Nonexistence of the Continued Fraction of a Quadratic Irrational
Number with a Given Sequence*, INTEGERS 26 (2026), Article A69, Theorem 3
(`integers-2026-A69-thm-3`). -/
public theorem sqrt_periodicCF_obstruction_count_of_odd (l : ℕ) (hl : Odd l)
    (hl3 : 3 ≤ l) :
    3 * (Set.ncard {v : Fin (l / 2) → ZMod 2 | ¬∃ a : ℕ → ℕ,
        (∀ i, 1 ≤ i → i < l → 0 < a i) ∧ (∀ i, 1 ≤ i → i < l → a i = a (l - i)) ∧
        (∀ j : Fin (l / 2), (a ((j : ℕ) + 1) : ZMod 2) = v j) ∧
        ∃ d a₀ : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) a₀ a l (2 * a₀)} : ℤ) =
      2 ^ (l / 2) - (-1) ^ (l / 2)
    := by
  classical
  have hs : {v : Fin (l / 2) → ZMod 2 | ¬∃ a : ℕ → ℕ,
      (∀ i, 1 ≤ i → i < l → 0 < a i) ∧ (∀ i, 1 ≤ i → i < l → a i = a (l - i)) ∧
      (∀ j : Fin (l / 2), (a ((j : ℕ) + 1) : ZMod 2) = v j) ∧
      ∃ d a₀ : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) a₀ a l (2 * a₀)} =
      {v | (parityPair (l / 2) v).1 + (parityPair (l / 2) v).2 = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, pattern_realizable_iff l hl hl3 v, not_not]
  rw [hs]
  have hc : (Set.ncard {v : Fin (l / 2) → ZMod 2 |
      (parityPair (l / 2) v).1 + (parityPair (l / 2) v).2 = 0} : ℤ) =
      obstructionSum (l / 2) := by
    rw [← Set.fintypeCard_eq_ncard, Fintype.card_subtype]
    unfold obstructionSum
    rw [Finset.sum_boole]
    simp only [Set.mem_ofPred_eq]
  rw [hc]
  exact (obstructionSum_formula (l / 2)).1

end

end MetaMathlibExt
