/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Coefficients of a stride remainder

`StrideRemainder.formula` describes a polynomial and the remainder of its power using the same
rectangular table of coefficients with two different choices of strides.
-/

open Polynomial

namespace StrideRemainder

variable {K : Type*} {w d : ℕ}

/-- **Polynomial with two strides.** A table of coefficients $a_{ij}$ with $0 \le i < d$ and
$0 \le j < w$ gives the polynomial $\sum_i \sum_j a_{ij} X^{ri+tj}$ for strides $r,t \in \mathbb N$.
An empty table gives the zero polynomial. -/
@[expose] public noncomputable def grid [Semiring K] (a : Fin d → Fin w → K) (r t : ℕ) : K[X] :=
  ∑ i, ∑ j, C (a i j) * X ^ (r * i.val + t * j.val)

private theorem reduce [Field K] [Fintype K] {s l : ℕ} (a : Fin d → Fin w → K)
    (hs : s = Fintype.card K ^ l) :
    X ^ (s * d) - X ∣ (grid a 1 d) ^ s - grid a s 1 := by
  have hexp (P : K[X]) : expand K s P = P ^ s := by
    have h : ⇑(expand K (Fintype.card K)) = fun f : K[X] => f ^ Fintype.card K :=
      funext FiniteField.Polynomial.expand_card
    rw [hs, expand_pow, h, pow_iterate]
  let φ := AdjoinRoot.mk (X ^ (s * d) - X : K[X])
  have hX : (φ X ^ s) ^ d = φ X := by
    rw [← pow_mul, ← map_pow, ← sub_eq_zero, ← map_sub]
    exact AdjoinRoot.mk_self
  rw [← hexp, ← AdjoinRoot.mk_eq_mk]
  change φ _ = φ _
  simp only [grid, map_sum, map_mul, map_pow, expand_C, expand_X, one_mul, pow_add, pow_mul, hX]

private theorem grid_eq_sum_monomial [Semiring K] (a : Fin d → Fin w → K) (r t : ℕ) :
    grid a r t = ∑ i, ∑ j, monomial (r * i.val + t * j.val) (a i j) := by
  simp only [grid, C_mul_X_pow_eq_monomial]

private theorem degree_grid_lt [Semiring K] (a : Fin d → Fin w → K) {r t n : ℕ}
    (h : ∀ i : Fin d, ∀ j : Fin w, r * i.val + t * j.val < n) :
    (grid a r t).degree < n := by
  rw [grid_eq_sum_monomial, ← mem_degreeLT]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    monomial_coe_mem_degreeLT ⟨_, h i j⟩ (a i j)

private theorem exists_grid [Semiring K] (G : K[X]) (hG : G.degree < ↑(w * d)) :
    ∃ a : Fin d → Fin w → K, G = grid a 1 d := by
  refine ⟨fun i j => G.coeff (i.val + d * j.val), ?_⟩
  let f (k : Fin (w * d)) := monomial k.val (G.coeff k.val)
  have hf : ∑ k, f k = G :=
    (G.sum_fin (monomial ·) monomial_zero_right hG).trans G.sum_monomial_eq
  -- The pair (j, i) corresponds to the coefficient of index i + d * j.
  rw [← Equiv.sum_comp (finProdFinEquiv (m := w) (n := d)) f, Fintype.sum_prod_type,
    Finset.sum_comm] at hf
  simp only [grid_eq_sum_monomial, one_mul]
  exact hf.symm

/-- **Coefficient formula for a stride remainder.** Let $K$ be a finite field of order $q$.
Take nonnegative integers $w,s,d,\ell$ with $w \le s$, $s = q^\ell$ and $d \ge 2$.
For $G,F \in K[X]$, the polynomial $G$ has degree below $wd$ and $F$ is the remainder of
$G^s$ modulo $X^{sd}-X$ if and only if one table of coefficients $a_{ij}$ gives
$G = \sum_{i<d}\sum_{j<w} a_{ij}X^{i+dj}$ and $F = \sum_{i<d}\sum_{j<w} a_{ij}X^{si+j}$.
The zero polynomial has degree $-\infty$. When $w = 0$, both sums are empty and $G = F = 0$.

Source: Jeroen Demeyer, *Recursively enumerable sets of polynomials over a finite field are
Diophantine*, Inventiones Mathematicae 170 (2007), 655–670, doi:10.1007/s00222-007-0078-6,
Section 3, equation (2) and Lemma 3, p. 658 (not read; unverified) -/
public theorem formula [Field K] [Fintype K] (w s d l : ℕ) (hw : w ≤ s)
    (hs : s = Fintype.card K ^ l) (hd : 2 ≤ d) (G F : K[X]) :
    (G.degree < ↑(w * d) ∧ F.degree < ↑(s * d) ∧ ∃ Q, G ^ s = (X ^ (s * d) - X) * Q + F) ↔
    ∃ a : Fin d → Fin w → K, G = grid a 1 d ∧ F = grid a s 1 := by
  have hF (a : Fin d → Fin w → K) : (grid a s 1).degree < ↑(s * d) := by
    apply degree_grid_lt
    intro i j
    rw [one_mul, add_comm, mul_comm s d]
    exact (finProdFinEquiv (i, j.castLE hw)).isLt
  constructor
  · rintro ⟨hG, hdeg, Q, hQ⟩
    obtain ⟨a, rfl⟩ := exists_grid G hG
    refine ⟨a, rfl, ?_⟩
    have hdvd : X ^ (s * d) - X ∣ F - grid a s 1 := by
      have h := reduce a hs
      rw [hQ, add_sub_assoc] at h
      exact (dvd_add_right (dvd_mul_right _ Q)).mp h
    have hspos : 0 < s := hs.symm ▸ pow_pos Fintype.card_pos l
    have hsd : 1 < s * d := lt_of_lt_of_le hd (Nat.le_mul_of_pos_left d hspos)
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_degree_lt hdvd
    rw [degree_X_pow_sub_X hsd]
    exact (degree_sub_le _ _).trans_lt (max_lt hdeg (hF a))
  · rintro ⟨a, rfl, rfl⟩
    obtain ⟨Q, hQ⟩ := reduce a hs
    refine ⟨degree_grid_lt a ?_, hF a, Q, sub_eq_iff_eq_add.mp hQ⟩
    intro i j
    rw [one_mul]
    exact (finProdFinEquiv (j, i)).isLt

end StrideRemainder
