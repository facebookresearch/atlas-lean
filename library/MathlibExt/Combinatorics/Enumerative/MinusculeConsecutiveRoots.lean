/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomial
import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm
import all MathlibExt.Combinatorics.Enumerative.MinusculePolynomialLogConcavity
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination

/-!
# Interlacing of consecutive type-A minuscule polynomials

Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, prove Theorem 5
using Chebyshev polynomials and differentiation. Here, after removing the common root at
zero, their closed form (Proposition 9) gives a three-term recurrence.
At a root of the middle polynomial, the two neighboring polynomials have opposite signs.
The intermediate value theorem locates a new root in every gap and in both outer intervals;
the degree accounts for all roots, with multiplicity.
-/

namespace MetaMathlibExt
namespace MinusculeRoots
open Polynomial Finset Filter Topology

private noncomputable abbrev R (d : ℕ) := minusculePolynomialA (d + 2)
private noncomputable abbrev Q (d : ℕ) := ((R d).map (algebraMap ℚ ℝ)).divX

private lemma recurrence (d : ℕ) :
    C ((d : ℚ) + 2) * R (d + 2) = C (2 * (d + 3 : ℚ)) * (1 + X) * R (d + 1) -
      C ((d : ℚ) + 4) * (1 - X) ^ 2 * R d := by
  let A : ℚ[X] := 1 + X
  let B : ℚ[X] := 1 - X
  have form (j : ℕ) : C 16 * X * (R (d + j)).comp (X ^ 2) =
      C (2 * ((d : ℚ) + j + 3)) * X *
        (A ^ (2 * d) * A ^ (2 * j + 4) + B ^ (2 * d) * B ^ (2 * j + 4)) -
      (A ^ (2 * d) * A ^ (2 * j + 6) - B ^ (2 * d) * B ^ (2 * j + 6)) := by
    rw [R, minusculePolynomialA_comp_sq]
    have e : 2 * (d + j + 2) = 2 * d + (2 * j + 4) := by omega
    simp only [e, pow_add, Nat.cast_add, Nat.cast_ofNat, A, B]; ring_nf
  apply expand_injective (R := ℚ) (by decide : 0 < 2)
  rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow]
  simp only [mul_comp, sub_comp, add_comp, pow_comp, C_comp, X_comp, one_comp]
  apply mul_left_cancel₀ (show C (16 : ℚ) * X ≠ 0 by simp)
  have f0 := form 0; have f1 := form 1; have f2 := form 2
  norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.add_zero, add_zero,
    Nat.reduceMul, Nat.reduceAdd] at f0 f1 f2
  simp only [A, B, map_mul, map_add, map_ofNat, map_one] at f0 f1 f2 ⊢
  linear_combination (C (d : ℚ) + 2) * f2 - 2 * (C (d : ℚ) + 3) * (1 + X ^ 2) * f1 +
    (C (d : ℚ) + 4) * (1 - X ^ 2) ^ 2 * f0

private lemma factor_zero (d : ℕ) : X * Q d = (R d).map (algebraMap ℚ ℝ) := by
  have h := X_mul_divX_add ((R d).map (algebraMap ℚ ℝ))
  have h0 : (R d).coeff 0 = 0 := by simp [R, coeff_minusculePolynomialA]
  simpa only [coeff_map, h0, map_zero, add_zero] using h

private lemma eval_recurrence (d : ℕ) (x : ℝ) :
    ((d : ℝ) + 2) * (Q (d + 2)).eval x = 2 * (d + 3 : ℝ) * (1 + x) * (Q (d + 1)).eval x -
      ((d : ℝ) + 4) * (1 - x) ^ 2 * (Q d).eval x := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (recurrence d)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, ← factor_zero] at h
  simp only [map_add, map_mul, map_ofNat, map_natCast] at h
  have eqn : C ((d : ℝ) + 2) * Q (d + 2) = C (2 * (d + 3 : ℝ)) * (1 + X) * Q (d + 1) -
      C ((d : ℝ) + 4) * (1 - X) ^ 2 * Q d := by
    apply mul_left_cancel₀ (X_ne_zero : (X : ℝ[X]) ≠ 0)
    simp only [map_add, map_mul, map_ofNat, map_natCast]
    linear_combination h
  simpa only [eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_X, eval_one] using
    congrArg (eval x) eqn

private lemma coeff_pos (d k : ℕ) (hk : k ≤ d) : 0 < (Q d).coeff k := by
  rw [Q, coeff_divX, coeff_map, R, coeff_minusculePolynomialA, ite_eq_left (Finset.mem_Icc.mpr
    ⟨by omega, by omega⟩)]
  apply Rat.cast_pos.mpr
  have hdiff : (0 : ℚ) < (d + 2 : ℕ) - (k + 1 : ℕ) :=
    sub_pos.mpr (by exact_mod_cast (by omega : k + 1 < d + 2))
  have hch : 0 < (2 * (d + 2) + 2).choose (2 * (k + 1) + 1) := Nat.choose_pos (by omega)
  positivity

private lemma degree (d : ℕ) : (Q d).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (coeff_pos d d le_rfl).ne'
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
  rw [Q, coeff_divX, coeff_map, R, coeff_minusculePolynomialA, ite_eq_right (by
    simp only [Finset.mem_Icc]; omega), map_zero]

private lemma lc_pos (d : ℕ) : 0 < (Q d).leadingCoeff := by
  simpa only [← coeff_natDegree, degree] using coeff_pos d d le_rfl

-- Number gaps from right to left: at a point in gap i exactly i factors x - r_j are negative.
private abbrev inGap {m} (r : Fin m → ℝ) (i : ℕ) (x : ℝ) :=
  (∀ j, j.val < i → x < r j) ∧ (∀ j, i ≤ j.val → r j < x)

private lemma sign_product {m} (r : Fin m → ℝ) (i : Fin (m + 1)) (x : ℝ)
    (h : inGap r i x) : 0 < (-1 : ℝ) ^ i.val * ∏ j, (x - r j) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    refine Fin.cases ?_ (fun k => ?_) i h
    · intro hh; simp only [Fin.val_zero, pow_zero, one_mul]
      exact mul_pos (sub_pos.mpr (hh.2 0 (by simp)))
        (prod_pos fun j _ => sub_pos.mpr (hh.2 j.succ (by simp)))
    · intro hh
      have tail := ih (fun j => r j.succ) k x ⟨fun j e => hh.1 j.succ (by simpa using e),
        fun j e => hh.2 j.succ (by simpa using e)⟩
      have neg := hh.1 0 (by simp)
      simpa only [Fin.val_succ, pow_succ] using (show 0 < (-1 : ℝ) ^ k.val * -1 *
        ((x - r 0) * ∏ j : Fin m, (x - r j.succ)) by
          nlinarith only [mul_pos (sub_pos.mpr neg) tail])

private abbrev factored (d : ℕ) (r : Fin d → ℝ) :=
  Q d = C (Q d).leadingCoeff * ∏ i, (X - C (r i))

private lemma factor_from_roots {d} (r : Fin d → ℝ) (hr : StrictAnti r)
    (hroot : ∀ i, (Q d).eval (r i) = 0) : factored d r := by
  let S : Finset ℝ := ⟨List.ofFn r, List.nodup_ofFn.mpr hr.injective⟩
  have hd : (Q d).degree = d := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (lc_pos d).ne'), degree]
  have re := roots_eq_of_degree_eq_card (p := Q d) (S := S) (by
    intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (show x ∈ List.ofFn r from hx); exact hroot i)
    (by change ((List.ofFn r).length : WithBot ℕ) = _; rw [List.length_ofFn, hd])
  have hc : (Q d).roots.card = (Q d).natDegree := by rw [re, degree]; exact List.length_ofFn
  simpa only [re, S, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply] using (C_leadingCoeff_mul_prod_multiset_X_sub_C hc).symm

private lemma far_left (d : ℕ) : ∀ᶠ x : ℝ in atBot, 0 < (-1 : ℝ) ^ d * (Q d).eval x := by
  have same := Asymptotics.IsEquivalent.refl (u := fun _ : ℝ => (-1 : ℝ) ^ d) (l := atBot)
  have h := same.mul (Q d).isEquivalent_atBot_lead
  apply h.eventually_pos
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  change 0 < (-1 : ℝ) ^ d * ((Q d).leadingCoeff * x ^ (Q d).natDegree)
  rw [degree, mul_left_comm, ← mul_pow, neg_one_mul]
  exact mul_pos (lc_pos d) (pow_pos (neg_pos.mpr hx) _)

private lemma root_between {p : ℝ[X]} {a b : ℝ} (hab : a < b) (i : ℕ)
    (ha : 0 < (-1 : ℝ) ^ (i + 1) * p.eval a) (hb : 0 < (-1 : ℝ) ^ i * p.eval b) :
    ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  let f (x : ℝ) := (-1 : ℝ) ^ i * p.eval x
  have neg : f a < 0 := by dsimp [f]; rw [pow_succ] at ha; linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hab.le (f := f)
    ((continuous_const.mul p.continuous).continuousOn)
    (show 0 ∈ Set.Ioo (f a) (f b) from ⟨neg, hb⟩)
  exact ⟨x, hx, (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))⟩

private structure Row (d : ℕ) where
  roots : Fin d → ℝ
  decreasing : StrictAnti roots
  negative : ∀ i, roots i < 0
  factor : factored d roots

private lemma Row.vanish {d} (s : Row d) (i : Fin d) : (Q d).eval (s.roots i) = 0 := by
  rw [s.factor, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]

-- A polynomial of degree m + 1 with alternating signs at m separators, positive at zero
-- and with its leading sign at the left endpoint, has one root in every open gap.
private lemma next_roots {m} (r : Fin m → ℝ) (hr : StrictAnti r) (hn : ∀ i, r i < 0)
    (sign : ∀ i : Fin m, 0 < (-1 : ℝ) ^ (i.val + 1) * (Q (m + 1)).eval (r i)) :
    ∃ s : Row (m + 1), ∀ i, inGap r i.val (s.roots i) := by
  have below : ∀ᶠ x : ℝ in atBot, ∀ i, x < r i := eventually_all.mpr fun i => eventually_lt_atBot _
  obtain ⟨L, hL, hneg, hsign⟩ :=
    (below.and ((eventually_lt_atBot (0 : ℝ)).and (far_left (m + 1)))).exists
  let e : Fin (m + 2) → ℝ := Fin.snoc (Fin.cons 0 r) L
  have ev (j : Fin m) : e j.succ.castSucc = r j := by
    simp only [e, Fin.snoc_castSucc, Fin.cons_succ]
  have first : e 0 = 0 := by change e (0 : Fin (m + 1)).castSucc = _; simp [e]
  have last : e (Fin.last (m + 1)) = L := by simp [e]
  have dec : StrictAnti e := by
    apply Fin.strictAnti_iff_succ_lt.mpr; intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, last]
      refine Fin.cases (motive := fun u => L < e u.castSucc) (by simpa [e] using hneg)
        (fun i => by rw [ev]; exact hL i) (Fin.last m)
    · change e k.succ.castSucc < e k.castSucc.castSucc
      rw [ev]; revert k
      cases m with
      | zero => intro i; exact i.elim0
      | succ m =>
        intro k; refine Fin.cases ?_ (fun i => ?_) k
        · change r 0 < e 0; rw [first]; exact hn 0
        · change r i.succ < e i.castSucc.succ.castSucc; rw [ev]; exact hr Fin.castSucc_lt_succ
  have signs (j : Fin (m + 2)) : 0 < (-1 : ℝ) ^ j.val * (Q (m + 1)).eval (e j) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [last] using hsign
    · refine Fin.cases ?_ (fun i => ?_) k
      · change 0 < (-1 : ℝ) ^ 0 * (Q (m + 1)).eval (e 0)
        rw [first, pow_zero, one_mul, ← coeff_zero_eq_eval_zero]
        exact coeff_pos _ 0 (Nat.zero_le _)
      · rw [ev]; exact sign i
  choose z hz hv using fun i : Fin (m + 1) =>
    root_between (dec (Fin.castSucc_lt_succ (i := i))) i.val (signs i.succ) (signs i.castSucc)
  have zdec : StrictAnti z := by
    intro i j hij
    exact (hz j).2.trans_le ((dec.antitone (show i.succ ≤ j.castSucc from hij)).trans (hz i).1.le)
  have zneg (i) : z i < 0 := (hz i).2.trans_le ((dec.antitone (Fin.zero_le _)).trans_eq first)
  refine ⟨⟨z, zdec, zneg, factor_from_roots z zdec hv⟩, fun i => ⟨fun j h => ?_, fun j h => ?_⟩⟩
  · change z i < r j
    have le := dec.antitone (show j.succ.castSucc ≤ i.castSucc from h)
    exact (hz i).2.trans_le (le.trans_eq (ev j))
  · change r j < z i
    rw [← ev j]
    have le := dec.antitone (show i.succ ≤ j.succ.castSucc from Nat.succ_le_succ h)
    exact le.trans_lt (hz i).1

private lemma consecutive (d : ℕ) :
    ∃ a : Row d, ∃ b : Row (d + 1), ∀ i, inGap a.roots i.val (b.roots i) := by
  induction d with
  | zero =>
    let r : Fin 0 → ℝ := Fin.elim0
    let a : Row 0 := ⟨r, fun i => i.elim0, fun i => i.elim0,
      factor_from_roots r (fun i => i.elim0) (fun i => i.elim0)⟩
    exact ⟨a, next_roots a.roots a.decreasing a.negative (fun i => i.elim0)⟩
  | succ d ih =>
    obtain ⟨a, b, gaps⟩ := ih
    refine ⟨b, next_roots b.roots b.decreasing b.negative (fun i => ?_)⟩
    let x := b.roots i
    have prev : 0 < (-1 : ℝ) ^ i.val * (Q d).eval x := by
      rw [a.factor, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C, mul_left_comm ((-1 : ℝ) ^ i.val)]
      exact mul_pos (lc_pos d) (sign_product a.roots i x (gaps i))
    have recEq := eval_recurrence d x
    rw [show (Q (d + 1)).eval x = 0 from b.vanish i, mul_zero, zero_sub] at recEq
    have eqn : ((d : ℝ) + 2) * ((-1 : ℝ) ^ (i.val + 1) * (Q (d + 2)).eval x) =
        ((d : ℝ) + 4) * (1 - x) ^ 2 * ((-1 : ℝ) ^ i.val * (Q d).eval x) := by
      rw [pow_succ]; linear_combination -((-1 : ℝ) ^ i.val) * recEq
    have hx : x < 0 := b.negative i
    exact pos_of_mul_pos_right (eqn ▸ mul_pos (mul_pos (by positivity)
      (sq_pos_of_pos (by linarith))) prev) (by positivity : 0 ≤ (d : ℝ) + 2)

-- Return to increasing order, with the common zero as the final root in each row.
private def full {d} (a : Row d) : Fin (d + 1) → ℝ := Fin.snoc (fun j => a.roots j.rev) 0

private lemma full_mono {d} (a : Row d) : Monotone (full a) := by
  intro i j; refine Fin.lastCases ?_ (fun v => ?_) j
  · intro _; rw [full, Fin.snoc_last]; refine Fin.lastCases ?_ (fun u => ?_) i
    · simp only [Fin.snoc_last, le_refl]
    · simpa only [Fin.snoc_castSucc] using (a.negative u.rev).le
  · refine Fin.lastCases ?_ (fun u h => ?_) i
    · intro h; exact False.elim ((Fin.castSucc_lt_last v).not_ge h)
    · simp only [full, Fin.snoc_castSucc]; exact a.decreasing.antitone (Fin.rev_le_rev.mpr h)

private lemma full_prod {d} (a : Row d) : (R d).map (algebraMap ℚ ℝ) =
    C (Q d).leadingCoeff * ∏ i, (X - C (full a i)) := by
  rw [← factor_zero, Fin.prod_univ_castSucc]
  simp only [full, Fin.snoc_castSucc, Fin.snoc_last, map_zero, sub_zero]
  rw [show (∏ i : Fin d, (X - C (a.roots i.rev))) = ∏ i : Fin d, (X - C (a.roots i)) from
    Equiv.prod_comp Fin.revPerm (fun i => X - C (a.roots i))]
  calc X * Q d = X * (C (Q d).leadingCoeff * ∏ i, (X - C (a.roots i))) := congrArg (X * ·) a.factor
       _ = _ := by ring

private lemma full_gaps {d} (a : Row d) (b : Row (d + 1))
    (h : ∀ i, inGap a.roots i.val (b.roots i)) (j : Fin (d + 1)) :
    full b j.castSucc ≤ full a j ∧ full a j ≤ full b j.succ := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [full, Fin.snoc_castSucc, Fin.snoc_last,
      show (Fin.last d).succ = Fin.last (d + 1) from rfl]
    exact ⟨(b.negative _).le, le_rfl⟩
  · rw [show i.castSucc.succ = i.succ.castSucc from rfl]
    simp only [full, Fin.snoc_castSucc, Fin.rev_castSucc, Fin.rev_succ]
    exact ⟨((h i.rev.succ).1 i.rev (by simp)).le,
      ((h i.rev.castSucc).2 i.rev (by simp)).le⟩

end MinusculeRoots

open Polynomial MinusculeRoots in
/-- **Interlacing of consecutive minuscule polynomials.** Let $n \ge 2$. There are nonzero real
numbers $c, d$ and real numbers $r_0 \le \dots \le r_{n-1}$ and $s_0 \le \dots \le s_{n-2}$ such
that the type-A minuscule polynomials factor over $\mathbb{R}$ as
$N_{n+1}(x) = c \prod_{i=0}^{n-1} (x - r_i)$ and $N_n(x) = d \prod_{j=0}^{n-2} (x - s_j)$, and
$r_j \le s_j \le r_{j+1}$ for every $j$ with $0 \le j \le n - 2$.

This is the interlacing $N_n \preceq N_{n+1}$, relation (1.2) of the paper written in increasing
order.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Theorem 5 (second part). -/
public theorem minusculePolynomialA_interlaces_succ (n : ℕ) (hn : 2 ≤ n) :
    ∃ (c d : ℝ) (r : Fin n → ℝ) (s : Fin (n - 1) → ℝ), c ≠ 0 ∧ d ≠ 0 ∧
      Monotone r ∧ Monotone s ∧
      (minusculePolynomialA (n + 1)).map (algebraMap ℚ ℝ) = C c * ∏ i, (X - C (r i)) ∧
      (minusculePolynomialA n).map (algebraMap ℚ ℝ) = C d * ∏ j, (X - C (s j)) ∧
      ∀ (j : ℕ) (hj : j + 1 < n),
        r ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ s ⟨j, Nat.lt_sub_of_add_lt hj⟩ ∧
          s ⟨j, Nat.lt_sub_of_add_lt hj⟩ ≤ r ⟨j + 1, hj⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨a,b,h⟩ := consecutive d
  rw [show 2 + d = d + 2 by omega]
  refine ⟨(Q (d + 1)).leadingCoeff, (Q d).leadingCoeff, full b, full a,
    (lc_pos _).ne', (lc_pos _).ne', full_mono b, full_mono a, full_prod b, full_prod a, ?_⟩
  intro j hj; exact full_gaps a b h ⟨j, by omega⟩

end MetaMathlibExt
