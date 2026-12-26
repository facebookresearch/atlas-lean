/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Polynomial bounds for the tableau sentence

The tableau sentence for graphs with `n` vertices uses `n ^ k₁` time steps and `n ^ k₂` stack
depths. For fixed polynomials (the certificate bound `p` and the time bound `q` of the
verifier) and a fixed window depth `d`, suitable exponents and a threshold `n₀` exist such that
for every `n ≥ n₀` the time steps cover the time bound `q` evaluated at `X + 1 + p(X)`,
where `X = 2 · size n + 1 + 3 n²` is the length of the canonical encoding of an `n`-vertex
graph, and the stack depths cover the input and `d` cells per step.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-- Every polynomial with natural-number coefficients is bounded by some `(j + c) ^ e` with
`1 ≤ c`. -/
private theorem eval_le_pow_add (p : Polynomial ℕ) :
    ∃ c e, 1 ≤ c ∧ ∀ j, p.eval j ≤ (j + c) ^ e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c1, e1, hc1, h1⟩ := hp
    obtain ⟨c2, e2, hc2, h2⟩ := hq
    refine ⟨c1 + c2, e1 + e2 + 1, by omega, fun j => ?_⟩
    have a1 : p.eval j ≤ (j + (c1 + c2)) ^ (e1 + e2) := (h1 j).trans
      ((Nat.pow_le_pow_left (by omega) e1).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have a2 : q.eval j ≤ (j + (c1 + c2)) ^ (e1 + e2) := (h2 j).trans
      ((Nat.pow_le_pow_left (by omega) e2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [Polynomial.eval_add, pow_succ]
    calc p.eval j + q.eval j
        ≤ (j + (c1 + c2)) ^ (e1 + e2) + (j + (c1 + c2)) ^ (e1 + e2) := Nat.add_le_add a1 a2
      _ = (j + (c1 + c2)) ^ (e1 + e2) * 2 := (Nat.mul_two _).symm
      _ ≤ (j + (c1 + c2)) ^ (e1 + e2) * (j + (c1 + c2)) := Nat.mul_le_mul_left _ (by omega)
  | monomial n a =>
    refine ⟨a + 1, n + 1, by omega, fun j => ?_⟩
    rw [Polynomial.eval_monomial, pow_succ']
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) n)

/-- **Exponents and threshold for the tableau sentence.** For polynomials $p$ and $q$ with
natural-number coefficients, a natural number $d$ and a list of natural numbers $c$, there are
$k_1 \ge 1$, $k_2 \ge 3$ and $n_0$ such that every $n \ge n_0$ satisfies, with $b$ the number of
binary digits of $n$ and $X = 2b + 1 + 3n^2$: $n \ge 2$, $d < n$, every entry of $c$ is below $n$,
$q(X + 1 + p(X)) \le n^{k_1} - 1$, and $X + 1 + p(X) + n^{k_1} d + 1 \le n^{k_2}$. -/
theorem exists_params (p q : Polynomial ℕ) (d : ℕ) (cs : List ℕ) :
    ∃ k1 k2 n0 : ℕ, 1 ≤ k1 ∧ 3 ≤ k2 ∧ ∀ n, n0 ≤ n →
      2 ≤ n ∧ d < n ∧ (∀ c ∈ cs, c < n) ∧
      q.eval (2 * n.size + 1 + 3 * (n * n) + 1 + p.eval (2 * n.size + 1 + 3 * (n * n))) ≤
        n ^ k1 - 1 ∧
      2 * n.size + 1 + 3 * (n * n) + 1 + p.eval (2 * n.size + 1 + 3 * (n * n)) +
        (n ^ k1 - 1 + 1) * d + 1 ≤ n ^ k2 := by
  obtain ⟨c, e, hc, hp⟩ := eval_le_pow_add p
  obtain ⟨c', e', hc', hq⟩ := eval_le_pow_add q
  refine ⟨(3 * e + 5) * e' + 1, (3 * e + 5) * e' + 1 + (3 * e + 4) + 2,
    max (max 8 (c + c')) (max (d + 1) (cs.sum + 1)), by omega, by omega, fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨h8, hcc⟩, hd, hcs⟩ := hn
  have hsize : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hn1 : 1 ≤ n := by omega
  -- the encoding length
  have hX : 2 * n.size + 1 + 3 * (n * n) + c ≤ n ^ 3 := by
    have : 8 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ h8
    have : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
    rw [pow_three]
    omega
  generalize hXd : 2 * n.size + 1 + 3 * (n * n) = X at hX ⊢
  have hpX : p.eval X ≤ n ^ (3 * e) :=
    (hp X).trans ((Nat.pow_le_pow_left hX e).trans (by rw [← pow_mul]))
  have hB : X + 1 + p.eval X + c' ≤ n ^ (3 * e + 4) := by
    have h1 : n ^ 3 ≤ n ^ (3 * e + 3) := Nat.pow_le_pow_right hn1 (by omega)
    have h2 : n ^ (3 * e) ≤ n ^ (3 * e + 3) := Nat.pow_le_pow_right hn1 (by omega)
    have h3 : n ^ (3 * e + 4) = n ^ (3 * e + 3) * n := pow_succ _ _
    have h4 : n ^ (3 * e + 3) * 3 ≤ n ^ (3 * e + 3) * n := Nat.mul_le_mul_left _ (by omega)
    have h5 : n ≤ n ^ (3 * e + 3) := Nat.le_self_pow (by omega) n
    omega
  generalize hBd : X + 1 + p.eval X = B at hB ⊢
  have hqB : q.eval B ≤ n ^ ((3 * e + 5) * e') := by
    refine (hq B).trans ((Nat.pow_le_pow_left (hB.trans ?_) e').trans (by rw [← pow_mul]))
    exact Nat.pow_le_pow_right hn1 (by omega)
  have hP : n ^ ((3 * e + 5) * e' + 1) = n ^ ((3 * e + 5) * e') * n := pow_succ _ _
  have hP1 : 1 ≤ n ^ ((3 * e + 5) * e') := Nat.one_le_pow _ _ (by omega)
  have hP2 : n ^ ((3 * e + 5) * e') * 2 ≤ n ^ ((3 * e + 5) * e') * n :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega, by omega, fun x hx => lt_of_le_of_lt (List.le_sum_of_mem hx) (by omega),
    by omega, ?_⟩
  -- the stack depth
  generalize hk : (3 * e + 5) * e' + 1 = k at hP ⊢
  have hk1 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
  rw [Nat.sub_add_cancel hk1]
  have hd' : n ^ k * d ≤ n ^ k * (n - 1) := Nat.mul_le_mul_left _ (by omega)
  have hBk : n ^ (3 * e + 4) ≤ n ^ (k + (3 * e + 4)) :=
    Nat.pow_le_pow_right hn1 (by omega)
  have hkk : n ^ k * n ≤ n ^ (k + (3 * e + 4)) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hn1 (by omega)
  have hsucc : n ^ (k + (3 * e + 4) + 2) = n ^ (k + (3 * e + 4)) * n * n := by
    rw [pow_succ, pow_succ]
  have hnn : n ^ (k + (3 * e + 4)) * 2 ≤ n ^ (k + (3 * e + 4)) * n * n := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (by omega : 2 ≤ n) (Nat.le_mul_of_pos_left n (by omega)))
  have hmul : n ^ k * (n - 1) + n ^ k = n ^ k * n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn1]
  omega

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
