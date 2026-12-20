/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum

/-!
# Quadratic-residue-weighted zero-sum constants

For an odd prime $p$, the squares of units in $\mathbb{Z}_p$ give both a weighted Davenport
constant and a consecutive weighted zero-sum constant of $3$. A zero term gives a singleton
block. Otherwise, fix weight $1$ at the middle term and use Mathlib's finite-field theorem on
sums of quadratic polynomials to find square coefficients at the endpoints. Dropping any zero
endpoint coefficients leaves a consecutive block. The lower bound uses a pair with no
square-weighted zero-sum subsequence.

## References

* Santanu Mondal, Krishnendu Paul, and Shameek Paul, *Zero-Sum Constants Related to the Jacobi
  Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, pp. 1–17, Theorem 5 (p. 2).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul/paul4.pdf
* For the Davenport constant: Sukumar Das Adhikari and Purusottam Rath, *Davenport constant
  with weights and some related questions*, INTEGERS 6 (2006), Article A30, pp. 1–6,
  Theorem 3(i) (p. 4). https://math.colgate.edu/~integers/g30/g30.pdf
* For the consecutive constant: Santanu Mondal, Krishnendu Paul, and Shameek Paul, *On a different
  weighted zero-sum constant*, Discrete Mathematics 346 (2023), Article 113350, Theorem 4.
  https://doi.org/10.1016/j.disc.2023.113350
* The endpoint coefficients come from Mathlib's `FiniteField.exists_root_sum_quadratic` in
  `Mathlib.FieldTheory.Finite.Basic`, applied to $xX^2$ and $yX^2-z$ for nonzero $x,y$.
* The two-term obstruction is reused from `exists_pair_units_avoiding_prime_squareWeights` in
  `MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum`, formalizing Krishnendu Paul and
  Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer Sequences 27 (2024),
  Article 24.6.6, pp. 1–16, Proposition 17 (p. 8).
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `ℤ_n` has an
`A`-weighted zero-sum subsequence; `D_A(n)` is its least element. -/
local notation "davenportSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i * x i = 0}

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `ℤ_n` has an
`A`-weighted zero-sum subsequence of consecutive terms; `C_A(n)` is its least element. -/
local notation "consecutiveSet" n:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧
      ∑ i ∈ Finset.Icc s t, a i * x i = 0}

set_option quotPrecheck false in
/-- `U(n)²`, the squares of units of `ℤ_n`. -/
local notation "unitSqSet" n:max => {x : ZMod n | ∃ y : ZMod n, IsUnit y ∧ y ^ 2 = x}

open Polynomial in
/-- **Sum of two scaled squares over an odd prime field.** For a prime `p ≠ 2`, nonzero
`x y : ZMod p`, and any `z : ZMod p`, some `u v : ZMod p` satisfy `u² * x + v² * y = z`.
The roots `u` and `v` need not be nonzero. -/
public lemma exists_scaled_squares_add_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (z : ZMod p) :
    ∃ u v : ZMod p, u ^ 2 * x + v ^ 2 * y = z := by
  have hf : (C x * X ^ 2).degree = 2 := degree_C_mul_X_pow 2 hx
  have hy2 : (C y * X ^ 2).degree = 2 := degree_C_mul_X_pow 2 hy
  have hlt : (C z).degree < (C y * X ^ 2).degree := by
    rw [hy2]
    exact degree_C_le.trans_lt (by decide)
  have hg : (C y * X ^ 2 - C z).degree = 2 := (degree_sub_eq_left_of_degree_lt hlt).trans hy2
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    omega
  obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub] at huv
  exact ⟨u, v, by linear_combination huv⟩

private lemma three_mem_consecutiveSet {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    3 ∈ consecutiveSet p (unitSqSet p) := by
  classical
  have := Fact.mk hp
  refine ⟨by decide, fun x => ?_⟩
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hz
    refine ⟨i, i, le_rfl, fun _ => 1, fun _ _ => ⟨1, isUnit_one, one_pow _⟩, ?_⟩
    simp [hi]
  push Not at hz
  obtain ⟨u, v, huv⟩ := exists_scaled_squares_add_eq hp2 (hz 0) (hz 2) (-x 1)
  let a : Fin 3 → ZMod p := ![u ^ 2, 1, v ^ 2]
  let s : Fin 3 := if u = 0 then 1 else 0
  let t : Fin 3 := if v = 0 then 1 else 2
  have hs : s ≤ (1 : Fin 3) := by dsimp [s]; split <;> decide
  have ht : (1 : Fin 3) ≤ t := by dsimp [t]; split <;> decide
  have hmem (i : Fin 3) : i ∈ Finset.Icc s t ↔ a i ≠ 0 := by
    by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0 <;> fin_cases i <;>
      simp [s, t, a, Finset.mem_Icc, hu0, hv0]
  have hsq (i : Fin 3) : ∃ r : ZMod p, r ^ 2 = a i := by
    fin_cases i
    · exact ⟨u, rfl⟩
    · exact ⟨1, by simp [a]⟩
    · exact ⟨v, rfl⟩
  have hsum : ∑ i, a i * x i = 0 := by
    simp [a, Fin.sum_univ_three]
    linear_combination huv
  refine ⟨s, t, hs.trans ht, a, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, hr⟩ := hsq i
    exact ⟨r, isUnit_iff_ne_zero.mpr (fun hr0 => (hmem i).mp hi (by simp [← hr, hr0])), hr⟩
  · rw [← hsum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hzero : a i = 0 := by simpa only [not_ne_iff] using mt (hmem i).mpr hi
    simp [hzero]

private lemma three_mem_lowerBounds_davenportSet {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (3 : ℕ) ∈ lowerBounds (davenportSet p (unitSqSet p)) := by
  intro k hk
  have := Fact.mk hp
  have hsub : unitSqSet p ⊆ squareSet p := by
    rintro a ⟨u, hu, rfl⟩
    exact mem_squareSet_iff.mpr ⟨(hu.pow 2).ne_zero, u, rfl⟩
  obtain ⟨hk0, hforce⟩ := hk
  by_contra! hlt
  have hsmall : k = 1 ∨ k = 2 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨I, ⟨i, hi⟩, a, ha, hsum⟩ := hforce (fun _ => 1)
    have hI : I = {i} := by
      ext j
      rw [Subsingleton.elim j i]
      simp [hi]
    have ha0 := (mem_squareSet_iff.mp (hsub (ha i hi))).1
    exact ha0 (by simpa [hI] using hsum)
  · obtain ⟨u, v, -, -, h⟩ := exists_pair_units_avoiding_prime_squareWeights p hp.two_le
      (hp.odd_of_ne_two hp2)
    have hblock : ¬HasWeightedZeroSumSubseq (squareSet p) ![u, v] := by
      simpa only [ZMod.cast_id', id] using h p hp (dvd_refl p)
    obtain ⟨I, hI, a, ha, hsum⟩ := hforce ![u, v]
    exact hblock ⟨I, hI, a, fun i hi => hsub (ha i hi), hsum⟩

/-- **Quadratic-residue-weighted zero-sum constants modulo a prime.** Let $p$ be an odd prime and
let $Q_p$ be the set of squares of units of $\mathbb{Z}_p = \mathbb{Z}/p\mathbb{Z}$. Then
$C_{Q_p}(p) = D_{Q_p}(p) = 3$. Here $D_{Q_p}(p)$ is the least positive integer $k$ such that every
sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}_p$ has a nonempty set $I$ of indices and weights
$a_i \in Q_p$ for $i \in I$ with $\sum_{i \in I} a_i x_i = 0$, and $C_{Q_p}(p)$ is defined in the
same way with $I$ restricted to a block $\{s, s+1, \dots, t\}$ of consecutive indices.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 5
(`jis-2024-24.1.7-thm-5`). -/
public theorem quadratic_residue_weighted_zero_sum_constants (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) :
    IsLeast (consecutiveSet p (unitSqSet p)) 3 ∧ IsLeast (davenportSet p (unitSqSet p)) 3 := by
  have hsub : consecutiveSet p (unitSqSet p) ⊆ davenportSet p (unitSqSet p) := by
    rintro k ⟨hk, hforce⟩
    refine ⟨hk, fun x => ?_⟩
    obtain ⟨s, t, hst, a, ha, hsum⟩ := hforce x
    exact ⟨Finset.Icc s t, ⟨s, Finset.mem_Icc.mpr ⟨le_rfl, hst⟩⟩, a, ha, hsum⟩
  have hcon := three_mem_consecutiveSet hp hp2
  have hlower := three_mem_lowerBounds_davenportSet hp hp2
  exact ⟨⟨hcon, fun _ hk => hlower (hsub hk)⟩, ⟨hsub hcon, hlower⟩⟩

end MetaMathlibExt
