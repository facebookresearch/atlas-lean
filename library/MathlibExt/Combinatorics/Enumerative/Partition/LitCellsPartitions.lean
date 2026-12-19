/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import MathlibExt.Combinatorics.Enumerative.Partition.LitCellsDecreasing
public import MathlibExt.Combinatorics.Enumerative.Partition.LitCellsIncreasing
public import MathlibExt.Combinatorics.Enumerative.Partition.TriangularQBinomial

import Mathlib.Data.List.GetD
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Ring

/-!
# Lit cells of weakly decreasing partitions with few parts

Statements from Aubrey Blecher, Arnold Knopfmacher, and Michael Mays, *Casting Light on
Integer Partitions*, INTEGERS 24 (2024), Article A56.

* `litCellsDecreasing_indiscrete`: the one-part partition `(n)` has `n` lit cells as a
  weakly decreasing bargraph (Section 5).
* `trianglePartitionSeries_zero`: the triangle partition series satisfies `T_q(0) = 1`
  (Definition 1).
* `litCellsDecreasing_le_generatingFunction` expresses the generating function for
  partitions with bounded length and bounded lit-cell count using triangular and
  Gaussian binomial coefficients (Proposition 5, eq. (13)).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

section Helpers

private noncomputable abbrev partialTriangle (r m : ℕ) : ℤ⟦X⟧ :=
  ∑ i ∈ Finset.range (m + 1), triangularQBinomial r i

private theorem partialTriangle_step (r m : ℕ) (hm : m + 1 ≤ r + 1) :
    partialTriangle (r + 1) (m + 1) =
      partialTriangle (r + 1) m + X ^ (m + 1) * partialTriangle r (m + 1) := by
  rw [partialTriangle, Finset.sum_range_succ]
  rw [triangularQBinomial_recursion.1 r (m + 1) hm]

private theorem gaussian_symmetric (d m : ℕ) :
    MathlibExt.gaussBinom (X : ℤ⟦X⟧) (d + m) m =
      MathlibExt.gaussBinom X (d + m) d := by
  have hn (a : ℕ) : MathlibExt.qPochFin (X : ℤ⟦X⟧) a ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [MathlibExt.qPochFin] at hc
  apply mul_right_cancel₀ (mul_ne_zero (hn m) (hn d))
  have hm := MathlibExt.gaussBinom_mul_qPochFin_mul_qPochFin
    (X : ℤ⟦X⟧) (d + m) m (by omega)
  have hd := MathlibExt.gaussBinom_mul_qPochFin_mul_qPochFin
    (X : ℤ⟦X⟧) (d + m) d (by omega)
  rw [show d + m - m = d by omega] at hm
  rw [show d + m - d = m by omega] at hd
  calc
    _ = MathlibExt.qPochFin X (d + m) := by simpa only [mul_assoc] using hm
    _ = _ := by rw [← hd]; ring

private noncomputable abbrev propagatedTriangle (s d m : ℕ) : ℤ⟦X⟧ :=
  ∑ i ∈ Finset.range (m + 1), triangularQBinomial s i * X ^ (i * d) *
    MathlibExt.gaussBinom X (d + m - i) (m - i)

private theorem propagatedTriangle_step (s d m : ℕ) :
    propagatedTriangle s (d + 1) (m + 1) =
      propagatedTriangle s (d + 1) m + X ^ (m + 1) * propagatedTriangle s d (m + 1) := by
  unfold propagatedTriangle
  rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1)]
  rw [mul_add (X ^ (m + 1) : ℤ⟦X⟧), Finset.mul_sum]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      triangularQBinomial s i * X ^ (i * (d + 1)) *
          MathlibExt.gaussBinom X (d + 1 + (m + 1) - i) (m + 1 - i) =
        triangularQBinomial s i * X ^ (i * (d + 1)) *
          MathlibExt.gaussBinom X (d + 1 + m - i) (m - i) +
        X ^ (m + 1) * (triangularQBinomial s i * X ^ (i * d) *
          MathlibExt.gaussBinom X (d + (m + 1) - i) (m + 1 - i)) := by
    have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [show d + 1 + (m + 1) - i = (d + 1 + m - i) + 1 by omega,
      show m + 1 - i = (m - i) + 1 by omega, MathlibExt.gaussBinom_succ_succ]
    rw [show d + (m + 1) - i = d + 1 + m - i by omega]
    have hx : (X : ℤ⟦X⟧) ^ (i * (d + 1)) * X ^ (m - i + 1) =
        X ^ (m + 1) * X ^ (i * d) := by
      rw [← pow_add, ← pow_add]
      congr 1
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc
      _ = triangularQBinomial s i * X ^ (i * (d + 1)) *
            MathlibExt.gaussBinom X (d + 1 + m - i) (m - i) +
          triangularQBinomial s i * (X ^ (i * (d + 1)) * X ^ (m - i + 1)) *
            MathlibExt.gaussBinom X (d + 1 + m - i) (m - i + 1) := by ring
      _ = _ := by rw [hx]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp only [Nat.sub_self, MathlibExt.gaussBinom_zero_right, mul_one,
    show d + (m + 1) - (m + 1) = d by omega,
    show d + 1 + (m + 1) - (m + 1) = d + 1 by omega]
  simp only [Nat.mul_add, Nat.mul_one, pow_add]
  ring

private theorem partialTriangle_eq_propagated (s d m : ℕ) (hm : m ≤ s + 1) :
    partialTriangle (s + d) m = propagatedTriangle s d m := by
  induction d generalizing m with
  | zero =>
    simp only [Nat.add_zero, propagatedTriangle, Nat.mul_zero, pow_zero, mul_one]
    unfold partialTriangle
    apply Finset.sum_congr rfl
    intro i _
    simp [MathlibExt.gaussBinom_self]
  | succ d ih =>
    induction m with
    | zero => simp [partialTriangle, propagatedTriangle, triangularQBinomial_zero_right]
    | succ m ihm =>
      rw [show s + (d + 1) = (s + d) + 1 by omega,
        partialTriangle_step (s + d) m (by omega),
        show s + d + 1 = s + (d + 1) by omega,
        ihm (by omega), ih (m + 1) hm, propagatedTriangle_step]

private theorem length_decreasingParts {n : ℕ} (p : Nat.Partition n) :
    (decreasingParts p).length = p.parts.card := by
  simp [decreasingParts]

private theorem litCellsDecreasing_le_iff {n k : ℕ} (p : Nat.Partition n) :
    litCellsDecreasing p ≤ k ↔
      ∀ i < p.parts.card, (decreasingParts p).getD i 0 + i ≤ k := by
  constructor
  · intro h i hi
    have hi' : i < (decreasingParts p).length := by rwa [length_decreasingParts]
    rw [List.getD_eq_getElem _ _ hi']
    exact le_trans (List.le_max_of_le' 0 (List.mem_mapIdx.mpr ⟨i, hi', rfl⟩) le_rfl) h
  · intro h
    apply List.max_le_of_forall_le
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ha
    simpa only [List.getD_eq_getElem _ _ hi] using h i (by rwa [length_decreasingParts] at hi)

private theorem countingSeries_eq_partialTriangle (k m : ℕ) :
    (mk fun n => ((Finset.univ.filter fun p : Nat.Partition n =>
      p.parts.card ≤ m ∧ litCellsDecreasing p ≤ k).card : ℤ)) = partialTriangle k m := by
  ext n
  let fits := Finset.univ.filter fun p : Nat.Partition n =>
    ∀ i < p.parts.card, (decreasingParts p).getD i 0 + i ≤ k
  simp only [partialTriangle, map_sum, triangularQBinomial, coeff_mk,
    ← Nat.cast_sum, Nat.cast_inj]
  rw [Finset.sum_congr rfl (g := fun i => (fits.filter fun p => p.parts.card = i).card)]
  · rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext p
    simp only [fits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      litCellsDecreasing_le_iff]
    exact ⟨fun ⟨hc, hf⟩ => ⟨hf, Nat.lt_succ_of_le hc⟩,
      fun ⟨hf, hc⟩ => ⟨Nat.le_of_lt_succ hc, hf⟩⟩
  · intro i _
    congr 1
    ext p
    simp only [fits, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hc, hf⟩ => ⟨hc ▸ hf, hc⟩, fun ⟨hf, hc⟩ => ⟨hc, hc.symm ▸ hf⟩⟩

private theorem partialTriangle_formula (k s : ℕ) (hsk : s ≤ k) :
    partialTriangle k (s + 1) =
      ∑ i ∈ Finset.range (s + 1), triangularQBinomial s i * X ^ (i * (k - s)) *
        MathlibExt.gaussBinom X (k + 1 - i) (k - s) := by
  have he := partialTriangle_eq_propagated s (k - s) (s + 1) le_rfl
  rw [Nat.add_sub_of_le hsk] at he
  rw [he]
  rw [propagatedTriangle, Finset.sum_range_succ]
  rw [triangularQBinomial_recursion.2.2.2.2 s (s + 1) (by omega)]
  simp only [zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : k - s + (s + 1) - i = (k - s) + (s + 1 - i) := by omega
  rw [ht, gaussian_symmetric]
  rw [show (k - s) + (s + 1 - i) = k + 1 - i by omega]

end Helpers

/-- **Lit cells of a one-part decreasing bargraph.** For every natural number $n \ge 1$, the
partition $(n)$ of $n$ with a single part has $n$ lit cells as a weakly decreasing bargraph.

Source: Aubrey Blecher, Arnold Knopfmacher, and Michael Mays, *Casting Light on Integer
Partitions*, INTEGERS 24 (2024), Article A56, Section 5 (lit cells of decreasing partitions). -/
public theorem litCellsDecreasing_indiscrete {n : ℕ} (hn : n ≠ 0) :
    litCellsDecreasing (Nat.Partition.indiscrete n) = n := by
  simp [litCellsDecreasing, decreasingParts, hn]

/-- **Triangle partition series at zero.** The triangle partition series $T_q(r)$ at $r = 0$
equals $1$, that is, $T_q(0) = 1$ in $\mathbb{Z}[[q]]$.

Source: Aubrey Blecher, Arnold Knopfmacher, and Michael Mays, *Casting Light on Integer
Partitions*, INTEGERS 24 (2024), Article A56, Definition 1. -/
public theorem trianglePartitionSeries_zero : trianglePartitionSeries 0 = 1 := by
  simp [trianglePartitionSeries, triangularQBinomial_zero_right]

/-- **Lit cells of weakly decreasing partitions with few parts.** Let $k$ and $s$ be natural
numbers with $s \le k$. Write $\binom{M}{m}_q$ for the Gaussian binomial coefficient, and $t[s, i]$
for the triangular $q$-binomial coefficient: the generating function of partitions with exactly
$i$ parts $x_1 \ge \cdots \ge x_i$ such that $x_j + j - 1 \le s$ for $1 \le j \le i$. Let
$\mathrm{lit}[k, s] \in \mathbb{Z}[[q]]$ be the power series whose coefficient of $q^n$ is the
number of partitions of $n$ with at most $s + 1$ parts and at most $k$ lit cells as weakly
decreasing bargraphs. Then
$$\mathrm{lit}[k, s] = \sum_{i=0}^{s} t[s, i] \, q^{i(k-s)} \binom{k + 1 - i}{k - s}_q.$$

Source: Aubrey Blecher, Arnold Knopfmacher, and Michael Mays, *Casting Light on Integer
Partitions*, INTEGERS 24 (2024), Article A56, Proposition 5, eq. (13)
(`integers-2024-A56-prop-5`). -/
public theorem litCellsDecreasing_le_generatingFunction {k s : ℕ} (hsk : s ≤ k) :
    (mk fun n => ((Finset.univ.filter fun p : Nat.Partition n =>
        p.parts.card ≤ s + 1 ∧ litCellsDecreasing p ≤ k).card : ℤ)) =
      ∑ i ∈ Finset.range (s + 1), triangularQBinomial s i * X ^ (i * (k - s)) *
        MathlibExt.gaussBinom X (k + 1 - i) (k - s)
    := by
  rw [countingSeries_eq_partialTriangle, partialTriangle_formula k s hsk]

end

end MetaMathlibExt
