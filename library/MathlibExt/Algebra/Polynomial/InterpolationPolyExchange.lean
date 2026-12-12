/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.Algebra.Polynomial.LowDegreeInterpolant

/-!
# Interpolation and Newton series of locally integer polynomial functions

For `f : ℤ → ℤ` and a finite set `Y ⊆ ℤ`, `interpolationPoly Y f` is the interpolation polynomial
`f_Y ∈ ℚ[x]` of `f` on `Y`. The main result, `MetaMathlibExt.interpolationPoly_exchange`, is
Borisov's exchange formula (Lemma 6 of *Locally Integer Polynomial Functions*): for a finite set
`X ⊆ ℤ` and `a, b ∉ X`,
`f_{X ∪ {a}} = f_{X ∪ {b}} + c (a - b) ∏_{z ∈ X} (x - z)`,
where `c` is the coefficient of `x^{|X|+1}` in `f_{X ∪ {a, b}}`.

The proof follows the source. A polynomial of degree at most `|S|` that vanishes on a finite set
`S` is its coefficient of `x^{|S|}` times `∏_{z ∈ S} (x - z)`. Hence
`f_{X ∪ {a, b}} = f_{X ∪ {d}} + c (x - d) ∏_{z ∈ X} (x - z)` for `d = a` and for `d = b`, and
subtracting these two identities gives the formula. The source writes disjoint unions, so it
assumes `a ≠ b`; the statement here also allows `a = b`, where both sides agree trivially.

Given a bijection from the natural numbers onto a set of integers `U`, every integer Newton
coefficient sequence gives a locally integer polynomial function on `U`, and every such function
has a unique sequence. The proof takes successive differences of the integral interpolants on
initial segments of the enumeration. At each node the new coefficient is determined because the
product of its differences from the preceding nodes is nonzero.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025), Article A41,
  pp. 1–16, Theorem 1, p. 4 (Newton series); Lemma 2, p. 3 (integrality of low-degree
  interpolants); Lemma 6 (Exchange Formula), p. 11.
  https://math.colgate.edu/~integers/z41/z41.pdf
* Sayak Sengupta, *Nilpotent polynomials over ℤ*, arXiv:2401.01435v3 (2024), Lemma 2.2,
  pp. 5–6 (a related integrality criterion, cited by Borisov before Lemma 2).
  https://arxiv.org/abs/2401.01435v3
-/

open Polynomial

namespace MetaMathlibExt

/-- A rational polynomial of degree at most `|S|` that vanishes on a finite set `S` of integers
is its coefficient of `x^{|S|}` times `∏_{z ∈ S} (x - z)`. -/
private theorem eq_C_coeff_mul_nodal_of_eval_eq_zero (S : Finset ℤ) {q : ℚ[X]}
    (hq : q.degree < ↑(S.card + 1)) (hS : ∀ z ∈ S, q.eval (z : ℚ) = 0) :
    q = C (q.coeff S.card) * Lagrange.nodal S (fun z : ℤ => (z : ℚ)) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero S (v := fun z : ℤ => (z : ℚ))
    Int.cast_injective.injOn ?_ fun z hz => ?_
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul]
    rcases hm.eq_or_lt with rfl | hlt
    · -- `∏_{z ∈ S} (x - z)` is monic of degree `|S|`.
      have h1 : (Lagrange.nodal S fun z : ℤ => (z : ℚ)).coeff S.card = 1 := by
        simpa only [Lagrange.natDegree_nodal] using
          (Lagrange.nodal_monic (s := S) (v := fun z : ℤ => (z : ℚ))).coeff_natDegree
      rw [h1, mul_one, sub_self]
    · have h2 : (Lagrange.nodal S fun z : ℤ => (z : ℚ)).coeff m = 0 := by
        apply coeff_eq_zero_of_degree_lt
        rw [Lagrange.degree_nodal]
        exact_mod_cast hlt
      have h3 : q.coeff m = 0 := by
        apply coeff_eq_zero_of_degree_lt
        exact hq.trans_le (by exact_mod_cast hlt)
      rw [h2, h3, mul_zero, sub_zero]
  · rw [eval_sub, eval_mul, eval_C, Lagrange.eval_nodal_at_node hz, mul_zero, sub_zero]
    exact hS z hz

/-- **Exchange formula for interpolation polynomials.** Let $f : \mathbb{Z} \to \mathbb{Z}$, and for
a finite set $Y \subseteq \mathbb{Z}$ write $f_Y \in \mathbb{Q}[x]$ for the interpolation polynomial
of $f$ on $Y$. Let $X \subseteq \mathbb{Z}$ be finite and $a, b \in \mathbb{Z} \setminus X$, and let
$c$ be the coefficient of $x^{|X|+1}$ in $f_{X \cup \{a, b\}}$. Then
$$f_{X \cup \{a\}} = f_{X \cup \{b\}} + c\,(a - b) \prod_{z \in X} (x - z).$$

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 6 (`integers-2025-A41-lem-6`). -/
public theorem interpolationPoly_exchange (X : Finset ℤ) {a b : ℤ} (ha : a ∉ X)
    (hb : b ∉ X) (f : ℤ → ℤ) :
    interpolationPoly (insert a X) f = interpolationPoly (insert b X) f +
      C ((interpolationPoly (insert a (insert b X)) f).coeff (X.card + 1) * ((a : ℚ) - b)) *
        ∏ z ∈ X, (Polynomial.X - C (z : ℚ)) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  set P := interpolationPoly (insert a (insert b X)) f with hP
  set c := P.coeff (X.card + 1)
  have hcard : (insert a (insert b X)).card = X.card + 1 + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]
  -- For `d = a, b`: `f_{X ∪ {a, b}} = f_{X ∪ {d}} + c (x - d) ∏_{z ∈ X} (x - z)`.
  have key : ∀ d, d ∈ insert a (insert b X) → d ∉ X →
      P = interpolationPoly (insert d X) f +
        C c * ((Polynomial.X - C (d : ℚ)) * ∏ z ∈ X, (Polynomial.X - C (z : ℚ))) := by
    intro d hd hdX
    have hdeg_d := degree_interpolationPoly_lt (insert d X) f
    rw [Finset.card_insert_of_notMem hdX] at hdeg_d
    have hdeg_P := degree_interpolationPoly_lt (insert a (insert b X)) f
    rw [hcard] at hdeg_P
    have h := eq_C_coeff_mul_nodal_of_eval_eq_zero (insert d X)
      (q := P - interpolationPoly (insert d X) f) ?_ ?_
    · rw [Finset.card_insert_of_notMem hdX, coeff_sub,
        coeff_eq_zero_of_degree_lt hdeg_d, sub_zero, Lagrange.nodal_insert_eq_nodal hdX] at h
      rw [sub_eq_iff_eq_add'] at h
      exact h
    · rw [Finset.card_insert_of_notMem hdX]
      rw [← mem_degreeLT] at hdeg_d hdeg_P ⊢
      exact Submodule.sub_mem _ hdeg_P (degreeLT_mono (Nat.le_succ _) hdeg_d)
    · intro z hz
      rw [eval_sub, hP, eval_interpolationPoly f (Finset.mem_of_subset ?_ hz),
        eval_interpolationPoly f hz, sub_self]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hd
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
  have hA := key a (Finset.mem_insert_self _ _) ha
  have hB := key b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hb
  rw [C_mul, C_sub]
  linear_combination hB - hA

/-- **Newton series of locally integer polynomial functions.** Let $U \subseteq \mathbb{Z}$, let
$\mathbb{N} = \{0, 1, 2, \dots\}$, and let $\sigma : \mathbb{N} \to U$ be a bijection. For a
sequence of integers $a = (a_k)_{k \in \mathbb{N}}$ define $f_a : U \to \mathbb{Z}$ by
$$f_a(u) = \sum_{k=0}^{\sigma^{-1}(u)} a_k \prod_{i=0}^{k-1} (u - \sigma(i)).$$
Then $f_a$ lies in the ring $\mathrm{LIP}(U)$ of locally integer polynomial functions on $U$ for
every sequence $a$, and every $f \in \mathrm{LIP}(U)$ equals $f_a$ for exactly one sequence $a$.

For $u = \sigma(m)$ every product with $k > m$ contains the factor $u - \sigma(m) = 0$, so $f_a$
is the formal series $\sum_{k \ge 0} a_k \prod_{i < k} (x - \sigma(i))$ evaluated at $x = u$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 1 (`integers-2025-A41-thm-1`), reindexed from `σ(1), σ(2), …`. -/
public theorem lipSubring_newton_series {U : Set ℤ} (σ : ℕ ≃ U) :
    (∀ a : ℕ → ℤ, (fun u : U => ∑ k ∈ Finset.range (σ.symm u + 1),
        a k * ∏ i ∈ Finset.range k, ((u : ℤ) - σ i)) ∈ lipSubring U) ∧
    ∀ f ∈ lipSubring U, ∃! a : ℕ → ℤ, (fun u : U => ∑ k ∈ Finset.range (σ.symm u + 1),
        a k * ∏ i ∈ Finset.range k, ((u : ℤ) - σ i)) = f := by
  classical
  let z (i : ℕ) : ℤ := σ i
  have hz : Function.Injective z := fun _ _ h => σ.injective (Subtype.ext h)
  constructor
  · intro a
    rw [mem_lipSubring_iff]
    intro T
    -- One truncation suffices for every node in the finite set.
    refine ⟨∑ k ∈ Finset.range (T.sup σ.symm + 1),
      C (a k) * ∏ i ∈ Finset.range k, (X - C (z i)), ?_⟩
    intro u hu
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Finset.le_sup hu))) ?_
    intro k _ hk
    have hi : σ.symm u ∈ Finset.range k := Finset.mem_range.mpr (by
      simp only [Finset.mem_range] at hk
      omega)
    rw [Finset.prod_eq_zero hi (by simp), mul_zero]
  · intro f hf
    let g (x : ℤ) : ℤ := if h : x ∈ U then f ⟨x, h⟩ else 0
    let S (k : ℕ) := (Finset.range k).image z
    let P (k : ℕ) := interpolationPoly (S k) g
    have hcard (k : ℕ) : (S k).card = k := by
      change ((Finset.range k).image z).card = k
      rw [Finset.card_image_of_injective _ hz, Finset.card_range]
    have hdeg (k : ℕ) : (P k).degree < k := by
      simpa only [P, hcard] using degree_interpolationPoly_lt (S k) g
    have heval (k i : ℕ) (hi : i < k) : (P k).eval (z i : ℚ) = (f (σ i) : ℚ) := by
      change (interpolationPoly (S k) g).eval (z i : ℚ) = _
      have hi' : z i ∈ S k := Finset.mem_image_of_mem z (Finset.mem_range.mpr hi)
      rw [eval_interpolationPoly g hi']
      simp [g, z]
    have hintegral (k : ℕ) : P k ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
      obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf ((Finset.range k).image σ)
      refine mem_lifts_of_degree_lt_of_eval_eq (S k) (P k) (by rw [hcard]; exact hdeg k) p ?_
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [heval k i (Finset.mem_range.mp hi)]
      exact_mod_cast (hp (σ i) (Finset.mem_image_of_mem σ hi)).symm
    choose Q hQ using fun k => (Polynomial.mem_lifts (P k)).mp (hintegral k)
    let a (k : ℕ) : ℤ := (Q (k + 1)).coeff k
    have haCoeff (k : ℕ) : (a k : ℚ) = (P (k + 1)).coeff k := by
      rw [← hQ (k + 1), coeff_map]
      rfl
    -- A successive difference vanishes on the earlier nodes and has degree at most k.
    have hstep (k : ℕ) : P (k + 1) = P k +
        C (a k : ℚ) * ∏ i ∈ Finset.range k, (X - C (z i : ℚ)) := by
      have hdiff : (P (k + 1) - P k).degree < ↑((S k).card + 1) := by
        rw [hcard, ← mem_degreeLT]
        exact Submodule.sub_mem _ (mem_degreeLT.mpr (hdeg (k + 1)))
          (degreeLT_mono (Nat.le_succ k) (mem_degreeLT.mpr (hdeg k)))
      have hvanish : ∀ x ∈ S k, (P (k + 1) - P k).eval (x : ℚ) = 0 := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hik := Finset.mem_range.mp hi
        rw [eval_sub, heval (k + 1) i (Nat.lt_succ_of_lt hik), heval k i hik, sub_self]
      have h := eq_C_coeff_mul_nodal_of_eval_eq_zero (S k) hdiff hvanish
      rw [hcard, coeff_sub, coeff_eq_zero_of_degree_lt (hdeg k), sub_zero, ← haCoeff,
        sub_eq_iff_eq_add', Lagrange.nodal_eq] at h
      simpa only [S, Finset.prod_image hz.injOn] using h
    have hpartial (k : ℕ) : P k = ∑ j ∈ Finset.range k,
        C (a j : ℚ) * ∏ i ∈ Finset.range j, (X - C (z i : ℚ)) := by
      induction k with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty]
        ext j
        rw [coeff_zero]
        exact coeff_eq_zero_of_degree_lt ((hdeg 0).trans_le (by exact_mod_cast Nat.zero_le j))
      | succ k ih => rw [hstep k, Finset.sum_range_succ, ih]
    have ha : (fun u : U => ∑ k ∈ Finset.range (σ.symm u + 1),
        a k * ∏ i ∈ Finset.range k, ((u : ℤ) - σ i)) = f := by
      funext u
      obtain ⟨m, rfl⟩ := σ.surjective u
      have h := heval (m + 1) m (Nat.lt_succ_self m)
      rw [hpartial] at h
      apply Int.cast_injective (α := ℚ)
      simpa only [Equiv.symm_apply_apply, Int.cast_sum, Int.cast_mul, Int.cast_prod,
        Int.cast_sub, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, z] using h
    refine ⟨a, ha, ?_⟩
    intro b hb
    funext m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have h := congrFun (hb.trans ha.symm) (σ m)
      simp only [Equiv.symm_apply_apply, Finset.sum_range_succ] at h
      have hprefix : (∑ k ∈ Finset.range m, b k * ∏ i ∈ Finset.range k, (z m - z i)) =
          ∑ k ∈ Finset.range m, a k * ∏ i ∈ Finset.range k, (z m - z i) :=
        Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
      change (∑ k ∈ Finset.range m, b k * ∏ i ∈ Finset.range k, (z m - z i)) +
          b m * (∏ i ∈ Finset.range m, (z m - z i)) =
        (∑ k ∈ Finset.range m, a k * ∏ i ∈ Finset.range k, (z m - z i)) +
          a m * (∏ i ∈ Finset.range m, (z m - z i)) at h
      rw [hprefix, add_right_inj] at h
      exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i hi =>
        sub_ne_zero.mpr (hz.ne (Nat.ne_of_lt (Finset.mem_range.mp hi)).symm)) h

end MetaMathlibExt
