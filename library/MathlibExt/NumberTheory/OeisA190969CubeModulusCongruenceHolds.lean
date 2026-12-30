/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`OpenConjectures/NumberTheory/OeisA190969` (Formal Conjectures), definitions and statement.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.NumberTheory.OeisA190969SquareModulusCongruenceHolds
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A cube modulus congruence for OEIS A190969

For every odd prime `p` congruent to 1, 2 or 4 modulo 7,
`MathlibExt.NumberTheory.OeisA190969Wanted.cubeModulusCongruence_holds` proves that the
binomial sum weighted by the recurrence at indices `4k` vanishes modulo `p³`.

The proof compares three substitutions in a truncated polynomial with cubed central
binomial coefficients. A differential equation and coefficient reflection give a product
identity modulo `p³`. At the two roots of `16t² = t - 1`, nonvanishing modulo `p` lets us
cancel a factor. The resulting equal values give the congruence by the recurrence.

The sequence is https://oeis.org/A190969, credited to Vladimir Joseph Stephan Orlovsky,
May 24 2011. Zhi-Wei Sun proposed the congruence on March 13, 2013.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA190969Wanted

/-- Zhi-Wei Sun, March 13, 2013: the separate modulo-cube claim in the three specified residue
classes: for every odd prime p ≡ 1, 2 or 4 (mod 7), `modularSum p 3 = 0`, that is, the same sum is ≡
0 (mod p³). -/
def cubeModulusCongruence : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 7 ∈ ({1, 2, 4} : Set ℕ) → modularSum p 3 = 0

noncomputable section

open Polynomial Finset

variable {R : Type*} [CommRing R]

-- Homogenize the truncated sum in G and H. The factor 256^(n-k) clears the
-- denominators, and the three pairs (G,H) below have degree at most two.
private def term (n k : ℕ) (G H : R[X]) : R[X] :=
  (Nat.centralBinom k : R[X]) ^ 3 * 256 ^ (n - k) * G ^ (n - k) * H ^ k

private def series (n : ℕ) (G H : R[X]) : R[X] :=
  ∑ k ∈ range (n + 1), term n k G H

private def q : R[X] := X * (1 - X)

private def δ (f : R[X]) : R[X] := 2 * q * derivative f

private def shift (r f : R[X]) : R[X] := δ f - r * (1 - X) * f

private def L (r f : R[X]) : R[X] :=
  shift r (shift r (shift r f)) - 4 * q * shift r f - 2 * δ q * f

private lemma shift_mul (r f g : R[X]) :
    shift r (f * g) = δ f * g + f * shift r g := by
  unfold shift δ
  rw [derivative_mul]
  ring

private lemma L_term {r f l : R[X]} (h : shift r f = l * f) :
    L r f = (l ^ 3 + 3 * l * δ l + δ (δ l) - 4 * q * l - 2 * δ q) * f := by
  have h' : shift r (shift r f) = (δ l + l * l) * f := by
    rw [h, shift_mul, h]
    ring
  unfold L
  rw [h', shift_mul, h]
  unfold δ
  simp only [map_add, derivative_mul]
  ring

private lemma shift_zero_eq (f : R[X]) : shift 0 f = δ f := by simp [shift]

private lemma δ_pow {f l : R[X]} (hf : δ f = l * f) (k : ℕ) :
    δ (f ^ k) = k * l * f ^ k := by
  induction k with
  | zero => simp [δ]
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, ← shift_zero_eq, shift_mul, shift_zero_eq, ih, hf]
    ring

private lemma δ_term {G H g h : R[X]} (hG : δ G = g * G) (hH : δ H = h * H)
    {n k : ℕ} (hk : k ≤ n) (r : R[X]) :
    shift r (term n k G H) =
      (((n : R[X]) - (k : R[X])) * g + (k : R[X]) * h - r * (1 - X)) * term n k G H := by
  have mul (a b : R[X]) : δ (a * b) = δ a * b + a * δ b := by
    unfold δ
    rw [derivative_mul]
    ring
  unfold shift term
  rw [mul, mul, δ_pow hG, δ_pow hH, Nat.cast_sub hk]
  have hz : δ ((Nat.centralBinom k : R[X]) ^ 3 * 256 ^ (n - k)) = 0 := by
    simp [δ, derivative_pow]
  rw [hz]
  ring

private lemma L_sum (r G H : R[X]) (m n : ℕ) :
    L r (∑ k ∈ range m, term n k G H) = ∑ k ∈ range m, L r (term n k G H) := by
  have add (a b : R[X]) : shift r (a + b) = shift r a + shift r b := by
    simp only [shift, δ, map_add]
    ring
  induction m with
  | zero => simp [L, shift, δ]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ← ih]
    unfold L
    simp only [add]
    ring

-- The recurrence for the central binomial coefficient cancels adjacent terms.
-- At the upper endpoint the remaining factor is (2n+1)³.
private lemma telescope {n : ℕ} (r G H K : R[X]) (hp : (2 * (n : R[X]) + 1) ^ 3 = 0)
    (step : ∀ k ≤ n, 4 * L r (term n k G H) =
      K * (32 * (k : R[X]) ^ 3 * G - (2 * (k : R[X]) + 1) ^ 3 * H) * term n k G H) :
    4 * L r (series n G H) = 0 := by
  have aux (m : ℕ) (hm : m ≤ n) :
      4 * (∑ k ∈ range m, L r (term n k G H)) =
        -(K * (32 * (m : R[X]) ^ 3 * G) * term n m G H) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih (by omega), step m (by omega)]
      have hc := congrArg (Nat.cast : ℕ → R[X]) (Nat.succ_mul_centralBinom_succ m)
      push_cast at hc
      have he : n - m = n - (m + 1) + 1 := by omega
      unfold term
      rw [he, pow_succ 256, pow_succ G, pow_succ H, Nat.cast_succ]
      linear_combination
        K * 32 * 256 ^ (n - (m + 1)) * G ^ (n - (m + 1)) * G * H ^ m * H *
          congrArg (fun x : R[X] => x ^ 3) hc
  rw [series, L_sum, sum_range_succ, mul_add, aux n le_rfl, step n le_rfl, hp]
  ring

-- These three polynomials satisfy the same third-order equation with shifts
-- 0, 2p and p, respectively, when p = 2n+1 and p³ vanishes.
private def left (n : ℕ) : R[X] := series n 1 (16 * X * (1 - X))
private def right (n : ℕ) : R[X] := series n (X ^ 2) (16 * (X - 1))
private def mid (n : ℕ) : R[X] := series n X (-(1 - X) ^ 2)

set_option maxHeartbeats 800000 in
-- Normalizing the third derivative expands the cubic in the summation index.
private lemma left_ode (n : ℕ) (hp : (2 * (n : R[X]) + 1) ^ 3 = 0) :
    4 * L 0 (left n : R[X]) = 0 := by
  apply telescope _ _ _ (1 - 2 * X) hp
  intro k hk
  rw [L_term (δ_term (g := 0) (h := 2 - 4 * X) (by simp [δ])
    (by simp [δ, q]; ring) hk 0)]
  simp [δ, q]
  ring

set_option maxHeartbeats 800000 in
-- Normalizing the third derivative expands the cubic in the summation index.
private lemma right_ode (n : ℕ) (hp : (2 * (n : R[X]) + 1) ^ 3 = 0) :
    4 * L (2 * (2 * (n : R[X]) + 1)) (right n : R[X]) = 0 := by
  apply telescope _ _ _ (X - 2) hp
  intro k hk
  rw [L_term (δ_term (g := 4 * (1 - X)) (h := -2 * X)
    (by simp [δ, q]; ring) (by simp [δ, q]; ring) hk _)]
  simp [δ, q]
  ring

set_option maxHeartbeats 800000 in
-- Normalizing the third derivative expands the cubic in the summation index.
private lemma mid_ode (n : ℕ) (hp : (2 * (n : R[X]) + 1) ^ 3 = 0) :
    4 * L (2 * (n : R[X]) + 1) (mid n : R[X]) = 0 := by
  apply telescope _ _ _ (-4 * (1 + X)) hp
  intro k hk
  rw [L_term (δ_term (g := 2 * (1 - X)) (h := -4 * X)
    (by simp [δ, q]; ring) (by simp [δ, q, sq]; ring) hk _)]
  simp [δ, q]
  ring

private def b₂ (r f : R[X]) := shift r (shift r f) - 4 * q * f
private def b₃ (r f : R[X]) := shift r (b₂ r f) - 6 * q * shift r f
private def b₄ (r f : R[X]) := shift r (b₃ r f) - 6 * q * b₂ r f
private def L₅ (r f : R[X]) := shift r (b₄ r f) - 4 * q * b₃ r f

private lemma shift_prod (r s f g : R[X]) :
    shift (r + s) (f * g) = shift r f * g + f * shift s g := by
  simp only [shift, δ, derivative_mul]
  ring

private lemma shift_add (r f g : R[X]) :
    shift r (f + g) = shift r f + shift r g := by
  simp only [shift, δ, map_add]
  ring

private lemma shift_nat (r f : R[X]) (n : ℕ) :
    shift r (n * f) = n * shift r f := by
  simp [shift, δ]
  ring

private def top (r f : R[X]) := shift r (shift r f) - 2 * q * f

private lemma top_shift {r f : R[X]} (hf : L r f = 0) :
    shift r (top r f) = 2 * q * shift r f := by
  unfold top L at *
  have h : shift r (shift r (shift r f) - 2 * q * f) =
      shift r (shift r (shift r f)) - 2 * shift r (q * f) := by
    simp [shift, δ]
    ring
  rw [h, shift_mul]
  linear_combination hf

-- The product of two solutions belongs to the fourth symmetric power.
private lemma product_ode {r s a b : R[X]} (ha : L r a = 0) (hb : L s b = 0) :
    L₅ (r + s) (a * b) = 0 := by
  have h₂ : b₂ (r + s) (a * b) =
      top r a * b + (shift r a * shift s b + shift r a * shift s b) + a * top s b := by
    unfold b₂ top
    rw [shift_prod, shift_add, shift_prod, shift_prod]
    ring
  have h₃ : b₃ (r + s) (a * b) =
      (3 : ℕ) * (top r a * shift s b + shift r a * top s b) := by
    rw [b₃, h₂]
    simp only [shift_add, shift_prod, top_shift ha, top_shift hb]
    unfold top
    ring
  have h₄ : b₄ (r + s) (a * b) = (6 : ℕ) * (top r a * top s b) := by
    rw [b₄, h₃, shift_nat, h₂]
    simp only [shift_add, shift_prod, top_shift ha, top_shift hb]
    unfold top
    ring
  rw [L₅, h₄, h₃, shift_nat, shift_prod, top_shift ha, top_shift hb]
  ring

private def low (k : ℕ) (f : R[X]) : Prop := ∀ j < k, f.coeff j = 0

private lemma low_mul_coeff {k : ℕ} {f : R[X]} (hf : low k f) (g : R[X]) :
    (g * f).coeff k = g.coeff 0 * f.coeff k := by
  rw [coeff_mul, sum_eq_single_of_mem (0, k) (by simp)]
  intro z hz hne
  obtain ⟨i, j⟩ := z
  simp only [mem_antidiagonal] at hz
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  rw [hf j (by omega), mul_zero]

private lemma low_mul {k : ℕ} {f : R[X]} (hf : low k f) (g : R[X]) :
    low k (g * f) := by
  intro j hj
  rw [low_mul_coeff (k := j) (fun i hi => hf i (by omega)), hf _ hj, mul_zero]

private lemma low_sub {k : ℕ} {f g : R[X]} (hf : low k f) (hg : low k g) :
    low k (f - g) := by
  intro i hi
  rw [coeff_sub, hf _ hi, hg _ hi, sub_zero]

private lemma shift_coeff {k : ℕ} {f : R[X]} (hf : low k f) (r : R[X]) :
    (shift r f).coeff k = (2 * (k : R) - r.coeff 0) * f.coeff k := by
  have eq : shift r f = (1 - X) * ((X * derivative f + X * derivative f) - r * f) := by
    unfold shift δ q
    ring
  have d (j : ℕ) : (X * derivative f).coeff j = f.coeff j * j := by
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
  have hl : low k (X * derivative f + X * derivative f) := by
    intro j hj
    rw [coeff_add, d, hf _ hj]
    ring
  rw [eq, low_mul_coeff (low_sub hl (low_mul hf r)), coeff_sub, coeff_sub, coeff_add, d,
    low_mul_coeff hf]
  simp
  ring

private lemma low_shift {k : ℕ} {f : R[X]} (hf : low k f) (r : R[X]) :
    low k (shift r f) := by
  intro j hj
  rw [shift_coeff (k := j) (fun i hi => hf i (by omega)), hf _ hj, mul_zero]

private lemma low_step {k : ℕ} {f g : R[X]} (hf : low k f) (hg : low k g)
    (r : R[X]) (a : R[X]) :
    low k (shift r f - a * q * g) ∧
    (shift r f - a * q * g).coeff k = (2 * (k : R) - r.coeff 0) * f.coeff k := by
  refine ⟨low_sub (low_shift hf _) (low_mul hg _), ?_⟩
  rw [coeff_sub, shift_coeff hf, low_mul_coeff hg]
  simp [q]

private lemma fifth_coeff {k : ℕ} {f : R[X]} (hf : low k f) (r : R[X]) :
    (L₅ r f).coeff k = (2 * (k : R) - r.coeff 0) ^ 5 * f.coeff k := by
  have h₁ := low_shift hf r
  have h₂ := low_step h₁ hf r 4
  have h₃ := low_step h₂.1 h₁ r 6
  have h₄ := low_step h₃.1 h₂.1 r 6
  unfold L₅ b₄ b₃ b₂
  rw [(low_step h₄.1 h₃.1 r 4).2, h₄.2, h₃.2, h₂.2, shift_coeff hf]
  ring

private lemma third_coeff {k : ℕ} {f : R[X]} (hf : low k f) (r : R[X]) :
    (L r f).coeff k = (2 * (k : R) - r.coeff 0) ^ 3 * f.coeff k := by
  have h₁ := low_shift hf r
  rw [L, coeff_sub, (low_step (low_shift h₁ r) h₁ r 4).2, shift_coeff h₁,
    shift_coeff hf, low_mul_coeff hf]
  simp [δ, q]
  ring

private lemma shift_linear (r f g : R[X]) (a b : R) :
    shift r (C a * f - C b * g) = C a * shift r f - C b * shift r g := by
  simp [shift, δ]
  ring

private lemma L_linear (r f g : R[X]) (a b : R) :
    L r (C a * f - C b * g) = C a * L r f - C b * L r g := by
  simp only [L, shift_linear]
  ring

private lemma fifth_linear (r f g : R[X]) (a b : R) :
    L₅ r (C a * f - C b * g) = C a * L₅ r f - C b * L₅ r g := by
  have h₂ : b₂ r (C a * f - C b * g) = C a * b₂ r f - C b * b₂ r g := by
    simp only [b₂, shift_linear]
    ring
  have h₃ : b₃ r (C a * f - C b * g) = C a * b₃ r f - C b * b₃ r g := by
    simp only [b₃, h₂, shift_linear]
    ring
  have h₄ : b₄ r (C a * f - C b * g) = C a * b₄ r f - C b * b₄ r g := by
    simp only [b₄, h₃, h₂, shift_linear]
    ring
  simp only [L₅, h₄, h₃, shift_linear]
  ring

private lemma deg_series {G H : R[X]} (hG : G.natDegree ≤ 2) (hH : H.natDegree ≤ 2)
    (n : ℕ) : (series n G H).natDegree ≤ 2 * n := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  simp only [mem_range] at hk
  unfold term
  have hc : ((Nat.centralBinom k : R[X]) ^ 3 * 256 ^ (n - k)).natDegree ≤ 0 := by
    compute_degree
  refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add hc (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hG))))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hH))).trans ?_)
  omega

private lemma reflect_power {G : R[X]} (hG : G.natDegree ≤ 2) (n : ℕ) :
    reflect (2 * n) (G ^ n) = (reflect 2 G) ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ, reflect_mul _ _ _ hG, ih, pow_succ]
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left n hG).trans (Nat.mul_comm _ _).le)

private lemma reflect_series {G H : R[X]} (hG : G.natDegree ≤ 2) (hH : H.natDegree ≤ 2)
    (n : ℕ) : reflect (2 * n) (series n G H) = series n (reflect 2 G) (reflect 2 H) := by
  let φ : R[X] →+ R[X] :=
    ⟨⟨reflect (2 * n), reflect_zero⟩, fun a b => reflect_add a b _⟩
  change φ (∑ k ∈ range (n + 1), term n k G H) = _
  rw [map_sum, series]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  change reflect (2 * n) (term n k G H) = _
  let a := (Nat.centralBinom k : R) ^ 3 * 256 ^ (n - k)
  have he : (Nat.centralBinom k : R[X]) ^ 3 * 256 ^ (n - k) = C a := by
    simp [a, map_ofNat]
  have hg : (G ^ (n - k)).natDegree ≤ 2 * (n - k) :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hG).trans (Nat.mul_comm _ _).le)
  have hh : (H ^ k).natDegree ≤ 2 * k :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hH).trans (Nat.mul_comm _ _).le)
  unfold term
  rw [he, mul_assoc, reflect_C_mul, show 2 * n = 2 * (n - k) + 2 * k by omega,
    reflect_mul _ _ hg hh, reflect_power hG, reflect_power hH, mul_assoc]

private lemma reflect_left (n : ℕ) : reflect (2 * n) (left n : R[X]) = right n := by
  have h : reflect 2 (16 * X * (1 - X) : R[X]) = 16 * (X - 1) := by
    rw [show (16 * X * (1 - X) : R[X]) = C 16 * X ^ 1 - C 16 * X ^ 2 by
      rw [map_ofNat]; ring, reflect_sub, reflect_C_mul_X_pow, reflect_C_mul_X_pow]
    simp [revAt_le, map_ofNat]
    ring
  rw [left, reflect_series (by simp) (by compute_degree), reflect_one, h, right]

private lemma reflect_mid (n : ℕ) : reflect (2 * n) (mid n : R[X]) = mid n := by
  have hx : reflect 2 (X : R[X]) = X := by
    simpa [revAt_le] using (reflect_C_mul_X_pow 2 1 (c := (1 : R)))
  have h : reflect 2 (-(1 - X) ^ 2 : R[X]) = -(1 - X) ^ 2 := by
    rw [show (-(1 - X) ^ 2 : R[X]) = C 2 * X ^ 1 - 1 - C 1 * X ^ 2 by
      rw [map_ofNat, map_one]; ring, reflect_sub, reflect_sub, reflect_one,
      reflect_C_mul_X_pow, reflect_C_mul_X_pow]
    simp [revAt_le, map_ofNat]
    ring
  rw [mid, reflect_series (by compute_degree; decide) (by compute_degree), hx, h]

private lemma eval_series {G H : R[X]} {x : R} (hg : eval x G = 1) (hh : eval x H = 0)
    (n : ℕ) : eval x (series n G H) = 256 ^ n := by
  rw [series, eval_finsetSum, sum_eq_single_of_mem 0 (by simp)]
  · simp [term, hg, Nat.centralBinom, eval_ofNat]
  · intro i _ hi
    simp [term, hh, zero_pow hi]

private lemma left_zero (n : ℕ) : (left n : R[X]).coeff 0 = 256 ^ n := by
  rw [coeff_zero_eq_eval_zero]
  exact eval_series (by simp) (by simp) n

private lemma at_one (n : ℕ) :
    eval (1 : R) (left n) = 256 ^ n ∧ eval (1 : R) (right n) = 256 ^ n ∧
    eval (1 : R) (mid n) = 256 ^ n := by
  exact ⟨eval_series (by simp) (by simp) n, eval_series (by simp) (by simp) n,
    eval_series (by simp) (by simp) n⟩

private lemma degree_bounds (n : ℕ) :
    (left n : R[X]).natDegree ≤ 2 * n ∧ (right n : R[X]).natDegree ≤ 2 * n ∧
    (mid n : R[X]).natDegree ≤ 2 * n := by
  unfold left right mid
  exact ⟨deg_series (by simp) (by compute_degree) n,
    deg_series (by compute_degree) (by compute_degree; decide) n,
    deg_series (by compute_degree; decide) (by compute_degree) n⟩

private lemma initial_unique {f : R[X]} {n d : ℕ} {r : R[X]}
    (h0 : f.coeff 0 = 0)
    (hu : ∀ k : ℕ, 0 < k → k ≤ 2 * n → IsUnit (2 * (k : R) - r.coeff 0))
    (hode : ∀ k, low k f → (2 * (k : R) - r.coeff 0) ^ d * f.coeff k = 0) :
    ∀ k ≤ 2 * n, f.coeff k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hz : k = 0
    · exact hz ▸ h0
    apply ((hu k (by omega) hk).pow d).mul_left_cancel
    rw [mul_zero]
    exact hode k fun i hi => ih i hi (by omega)

-- The differential equation fixes the coefficients through degree 2n up to a
-- common scalar. Reflection then determines the remaining coefficients.
private lemma fifth_unique {n : ℕ} {r f g : R[X]}
    (hu : ∀ k : ℕ, 0 < k → k ≤ 2 * n → IsUnit (2 * (k : R) - r.coeff 0))
    (hf : L₅ r f = 0) (hg : L₅ r g = 0)
    (df : f.natDegree ≤ 2 * n + 2 * n) (dg : g.natDegree ≤ 2 * n + 2 * n)
    (rf : reflect (2 * n + 2 * n) f = f) (rg : reflect (2 * n + 2 * n) g = g) :
    C (g.coeff 0) * f = C (f.coeff 0) * g := by
  let u := C (g.coeff 0) * f - C (f.coeff 0) * g
  have hz : L₅ r u = 0 := by unfold u; rw [fifth_linear, hf, hg]; ring
  have hi : ∀ k ≤ 2 * n, u.coeff k = 0 := by
    apply initial_unique (d := 5) _ hu
    · intro k hk
      rw [← fifth_coeff hk, hz, coeff_zero]
    · simp [u, mul_comm]
  apply sub_eq_zero.mp
  change u = 0
  ext k
  rw [coeff_zero]
  by_cases hk : k ≤ 2 * n
  · exact hi k hk
  by_cases hk' : k ≤ 2 * n + 2 * n
  · have hr : reflect (2 * n + 2 * n) u = u := by
      unfold u
      rw [reflect_sub, reflect_C_mul, reflect_C_mul, rf, rg]
    rw [← hr, coeff_reflect, revAt_le hk']
    exact hi _ (by omega)
  · simp [u, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (df.trans_lt (lt_of_not_ge hk')),
      coeff_eq_zero_of_natDegree_lt (dg.trans_lt (lt_of_not_ge hk'))]

private lemma normalized {f g : R[X]} (h : C (g.coeff 0) * f = C (f.coeff 0) * g)
    (h1 : eval 1 f = eval 1 g) (hu : IsUnit (eval 1 f)) (h0 : IsUnit (f.coeff 0)) :
    f = g := by
  have he := congrArg (eval 1) h
  simp only [eval_mul, eval_C, ← h1] at he
  rw [hu.mul_right_cancel he] at h
  exact (h0.map C).mul_left_cancel h

variable {p n : ℕ} [Fact p.Prime]

private lemma small_ne (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 :=
  fun he => Nat.not_dvd_of_pos_of_lt hk hkp ((ZMod.natCast_eq_zero_iff _ _).mp he)

private lemma two_ne (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using small_ne 2 (by decide) hp

private lemma scale_unit (h : IsUnit (2 : R)) (m : ℕ) : IsUnit ((256 : R) ^ m) := by
  rw [show (256 : R) = 2 ^ 8 by ring]
  exact (h.pow _).pow _

private lemma mod_prime (hp : 2 < p) (hn : 2 * n + 1 = p) :
    (left n : (ZMod p)[X]) = mid n := by
  have h2 := (two_ne hp).isUnit
  have h4 : IsUnit (4 : (ZMod p)[X]) := by
    simpa [map_ofNat, show (4 : (ZMod p)[X]) = 2 ^ 2 by ring] using (h2.map C).pow 2
  have he : (2 * (n : (ZMod p)[X]) + 1) = 0 := by
    have hh : (p : (ZMod p)[X]) = 0 := by
      rw [← map_natCast (C : ZMod p →+* (ZMod p)[X]), ZMod.natCast_self, map_zero]
    simpa using (congrArg (Nat.cast : ℕ → (ZMod p)[X]) hn).trans hh
  have hc := mid_ode n (show (2 * (n : (ZMod p)[X]) + 1) ^ 3 = 0 by rw [he]; simp)
  have ha := left_ode n (show (2 * (n : (ZMod p)[X]) + 1) ^ 3 = 0 by rw [he]; simp)
  rw [he] at hc
  have h₁ := at_one (R := ZMod p) n
  refine normalized ?_ (h₁.1.trans h₁.2.2.symm) (h₁.1.symm ▸ scale_unit h2 n)
    (by rw [left_zero]; exact scale_unit h2 n)
  let u : (ZMod p)[X] := C ((mid n : (ZMod p)[X]).coeff 0) * left n -
    C ((left n : (ZMod p)[X]).coeff 0) * mid n
  have hz : L 0 u = 0 := by
    unfold u
    rw [L_linear, h4.mul_left_cancel (ha.trans (mul_zero _).symm),
      h4.mul_left_cancel (hc.trans (mul_zero _).symm)]
    ring
  have hi : ∀ k ≤ 2 * n, u.coeff k = 0 := by
    refine initial_unique (d := 3) (r := 0) (by simp [u, mul_comm]) ?_ ?_
    · intro k hk hkp
      simpa using (mul_ne_zero (two_ne hp) (small_ne k hk (by omega : k < p))).isUnit
    · intro k hk
      rw [← third_coeff hk, hz, coeff_zero]
  obtain ⟨da, _, dc⟩ := degree_bounds (R := ZMod p) n
  apply sub_eq_zero.mp
  change u = 0
  ext k
  rw [coeff_zero]
  by_cases hk : k ≤ 2 * n
  · exact hi _ hk
  · simp [u, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (da.trans_lt (lt_of_not_ge hk)),
      coeff_eq_zero_of_natDegree_lt (dc.trans_lt (lt_of_not_ge hk))]

private abbrev reduce (p : ℕ) : ZMod (p ^ 3) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) _

private lemma lift_unit {a : ZMod (p ^ 3)} (ha : reduce p a ≠ 0) : IsUnit a := by
  have hp := Fact.out (p := p.Prime)
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  apply hp.coprime_pow_of_not_dvd
  intro h
  apply ha
  rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
  exact h

private lemma map_series {S : Type*} [CommRing S] (φ : R →+* S) (G H : R[X]) (n : ℕ) :
    (series n G H).map φ = series n (G.map φ) (H.map φ) := by
  simp [series, term, Polynomial.map_sum, Polynomial.map_ofNat]

private lemma two_unit (hp : 2 < p) : IsUnit (2 : ZMod (p ^ 3)) :=
  lift_unit (by rw [map_ofNat]; exact two_ne hp)

-- The products have the same total shift 2p. Both are fixed by reflection
-- because it exchanges left and right and fixes mid. Evaluation at 1 fixes the scale.
private lemma product_identity (hp : 2 < p) (hn : 2 * n + 1 = p) :
    (mid n * mid n : (ZMod (p ^ 3))[X]) = left n * right n := by
  have h2 := two_unit hp
  have h4 : IsUnit (4 : (ZMod (p ^ 3))[X]) := by
    simpa [map_ofNat, show (4 : (ZMod (p ^ 3))[X]) = 2 ^ 2 by ring] using (h2.map C).pow 2
  let r : (ZMod (p ^ 3))[X] := 2 * (n : (ZMod (p ^ 3))[X]) + 1
  have hr : r = (p : (ZMod (p ^ 3))[X]) := by
    unfold r
    simpa using congrArg (Nat.cast : ℕ → (ZMod (p ^ 3))[X]) hn
  have he : r ^ 3 = 0 := by
    rw [hr, ← Nat.cast_pow, ← map_natCast (C : ZMod (p ^ 3) →+* (ZMod (p ^ 3))[X]),
      ZMod.natCast_self, map_zero]
  have ha := h4.mul_left_cancel ((left_ode n he).trans (mul_zero _).symm)
  have hb := h4.mul_left_cancel ((right_ode n he).trans (mul_zero _).symm)
  have hc := h4.mul_left_cancel ((mid_ode n he).trans (mul_zero _).symm)
  have h₁ := at_one (R := ZMod (p ^ 3)) n
  refine normalized ?_ (by simp only [eval_mul, h₁.1, h₁.2.1, h₁.2.2])
    (by rw [eval_mul, h₁.2.2]; exact (scale_unit h2 n).mul (scale_unit h2 n)) ?_
  · obtain ⟨da, db, dc⟩ := degree_bounds (R := ZMod (p ^ 3)) n
    have h := product_ode ha hb
    rw [zero_add, two_mul] at h
    refine fifth_unique (n := n) ?_ (product_ode hc hc) h
      (natDegree_mul_le.trans (Nat.add_le_add dc dc))
      (natDegree_mul_le.trans (Nat.add_le_add da db)) ?_ ?_
    · intro k hk hkp
      apply lift_unit
      change reduce p (2 * k - (r + r).coeff 0) ≠ 0
      rw [hr, coeff_add, ← map_natCast (C : ZMod (p ^ 3) →+* (ZMod (p ^ 3))[X]) p,
        coeff_C_zero]
      simp only [map_sub, map_add, map_natCast, ZMod.natCast_self, add_zero, sub_zero,
        map_mul, map_ofNat]
      exact mul_ne_zero (two_ne hp) (small_ne k hk (by omega))
    · rw [reflect_mul _ _ dc dc, reflect_mid]
    · rw [reflect_mul _ _ da db, reflect_left, ← reflect_left, reflect_reflect, mul_comm]
  · have hu : IsUnit ((mid n : (ZMod (p ^ 3))[X]).coeff 0) := by
      apply lift_unit
      rw [← coeff_map, mid, map_series, Polynomial.map_X, Polynomial.map_neg,
        Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
        ← mid, ← mod_prime hp hn, left_zero]
      exact (scale_unit (two_ne hp).isUnit n).ne_zero
    rw [low_mul_coeff (k := 0) (by intro i hi; omega)]
    exact hu.mul hu

private lemma raise_order {f : R[X]} {t : R} (ht : 2 * t * (1 - t) ≠ 0)
    [IsDomain R] {k : ℕ} (hk : (k : R) + 1 ≠ 0)
    (hf : low (k + 1) (taylor t f)) (hd : low (k + 1) (taylor t (δ f))) :
    low (k + 2) (taylor t f) := by
  intro i hi
  by_cases he : i = k + 1
  · subst i
    have hl : low k (derivative (taylor t f)) := by
      intro j hj
      rw [coeff_derivative, hf _ (by omega), zero_mul]
    have h := hd k (by omega)
    rw [δ, taylor_mul, taylor_derivative, low_mul_coeff hl, taylor_coeff_zero,
      coeff_derivative] at h
    have hn : eval t (2 * q) ≠ 0 := by simpa [q, eval_ofNat, mul_assoc] using ht
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).resolve_right hk
  · exact hf i (by omega)

-- At a regular point, the equation propagates three vanishing initial values to
-- all Taylor coefficients of order below p. The degree bound makes this sufficient.
private lemma regular_unique (hp : 2 < p) (hn : 2 * n + 1 = p) {x : ZMod p}
    (hx : 2 * x * (1 - x) ≠ 0) (h₀ : eval x (left n) = 0)
    (h₁ : eval x (δ (left n)) = 0) (h₂ : eval x (δ (δ (left n))) = 0) : False := by
  have hz : 2 * (n : (ZMod p)[X]) + 1 = 0 := by
    simpa using (congrArg (Nat.cast : ℕ → (ZMod p)[X]) hn).trans
      (show (p : (ZMod p)[X]) = 0 by
        rw [← map_natCast (C : ZMod p →+* (ZMod p)[X]), ZMod.natCast_self, map_zero])
  have hu : IsUnit (4 : (ZMod p)[X]) := by
    simpa [map_ofNat, show (4 : (ZMod p)[X]) = 2 ^ 2 by ring] using
      ((two_ne hp).isUnit.map C).pow 2
  have he := hu.mul_left_cancel ((left_ode n (by rw [hz]; simp)).trans (mul_zero _).symm)
  simp only [L, shift_zero_eq, sub_eq_zero] at he
  let f : (ZMod p)[X] := left n
  have aux (k : ℕ) (hk : k < p) : low (k + 1) (taylor x f) ∧
      low (k + 1) (taylor x (δ f)) ∧ low (k + 1) (taylor x (δ (δ f))) := by
    induction k with
    | zero =>
      simp [low, taylor_coeff_zero, f, h₀, h₁, h₂]
    | succ k ih =>
      obtain ⟨ha, hb, hc⟩ := ih (by omega)
      have hd : low (k + 1) (taylor x (δ (δ (δ f)))) := by
        change δ (δ (δ f)) - 4 * q * δ f = 2 * δ q * f at he
        rw [sub_eq_iff_eq_add.mp he, map_add, taylor_mul, taylor_mul x (4 * q)]
        intro j hj
        rw [coeff_add, low_mul ha _ j hj, low_mul hb _ j hj, add_zero]
      have hu' : (k : ZMod p) + 1 ≠ 0 := by
        simpa using small_ne (k + 1) (by omega) hk
      exact ⟨raise_order hx hu' ha hb, raise_order hx hu' hb hc, raise_order hx hu' hc hd⟩
  have z : taylor x f = 0 := by
    ext j
    rw [coeff_zero]
    by_cases hj : j < p
    · exact (aux j hj).1 _ (by omega)
    · apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_taylor]
      exact (degree_bounds (R := ZMod p) n).1.trans_lt (by omega)
  have h := (taylor_eq_zero _ _).mp z
  have hh := left_zero (R := ZMod p) n
  change (f.coeff 0) = _ at hh
  rw [h, coeff_zero] at hh
  exact (scale_unit (two_ne hp).isUnit n).ne_zero hh.symm

private lemma special_term {t : R} (ht : 16 * t ^ 2 = t - 1) {k : ℕ} (hk : k ≤ n) :
    eval t (term n k X (-(1 - X) ^ 2)) =
      t ^ n * eval t (term n k 1 (16 * X * (1 - X))) := by
  have h : -(1 - t) ^ 2 = t * (16 * t * (1 - t)) := by
    linear_combination (t - 1) * ht
  simp only [term, eval_mul, eval_pow, eval_neg, eval_X, eval_one, eval_sub, eval_ofNat,
    h, mul_pow, one_pow]
  rw [show t ^ n = t ^ (n - k) * t ^ k by rw [← pow_add, Nat.sub_add_cancel hk]]
  ring

-- The first two derivatives measure the first two moments of the summation index.
private def moment (n : ℕ) (G H : R[X]) (i : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), (k : R[X]) ^ i * term n k G H

private lemma derivatives {G H u v : R[X]}
    (h : ∀ k ≤ n, δ (term n k G H) = (u + v * k) * term n k G H) :
    δ (series n G H) = u * series n G H + v * moment n G H 1 ∧
    δ (δ (series n G H)) = (δ u + u ^ 2) * series n G H +
      (δ v + 2 * u * v) * moment n G H 1 + v ^ 2 * moment n G H 2 := by
  have hd (i : ℕ) : δ (moment n G H i) =
      u * moment n G H i + v * moment n G H (i + 1) := by
    unfold moment
    rw [δ, map_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have he := h k (Nat.le_of_lt_succ (mem_range.mp hk))
    rw [δ] at he
    rw [derivative_mul, derivative_pow, derivative_natCast, mul_zero, zero_mul, zero_add,
      pow_succ]
    linear_combination (k : R[X]) ^ i * he
  have h₀ : moment n G H 0 = series n G H := by simp [moment, series]
  have h₁ := hd 0
  rw [h₀] at h₁
  refine ⟨h₁, ?_⟩
  have dm (a b : R[X]) : δ (a * b) = δ a * b + a * δ b := by
    rw [← shift_zero_eq, shift_mul, shift_zero_eq]
  have da (a b : R[X]) : δ (a + b) = δ a + δ b := by simp [δ, mul_add]
  rw [h₁, da, dm, dm v, h₁, hd 1]
  ring

private lemma special_moment {t : R} (ht : 16 * t ^ 2 = t - 1) (he : t ^ n = 1) (i : ℕ) :
    eval t (moment n X (-(1 - X) ^ 2) i) =
      eval t (moment n 1 (16 * X * (1 - X)) i) := by
  rw [moment, moment, eval_finsetSum, eval_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  rw [eval_mul, eval_mul, special_term ht (Nat.le_of_lt_succ (mem_range.mp hk)), he, one_mul]

-- At these roots t is a square, so t^n = 1 and the two series have equal moments.
-- If their value vanished, comparing derivatives would kill the first moment with
-- factor 2(2-t), then the second with factor -12t(2-t). Both factors are units.
private lemma nonvanishing (hp : 7 < p) (hn : 2 * n + 1 = p) {t : ZMod p}
    (ht : 16 * t ^ 2 = t - 1) : eval t (left n) ≠ 0 := by
  have h2 := two_ne (show 2 < p by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using small_ne 3 (by decide) (by omega : 3 < p)
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using small_ne 7 (by decide) hp
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have ht1 : 1 - t ≠ 0 := by
    intro h
    have h16 : (16 : ZMod p) ≠ 0 := by
      rw [show (16 : ZMod p) = 2 ^ 4 by ring]
      exact pow_ne_zero _ h2
    simp [← sub_eq_zero.mp h, h16] at ht
  have ht2 : 2 - t ≠ 0 := by
    intro h
    apply mul_ne_zero (pow_ne_zero 2 h3) h7
    rw [← sub_eq_zero.mp h] at ht
    linear_combination ht
  have he : t ^ n = 1 := by
    have hs : ((1 + 4 * t) / 3) ^ 2 = t := by
      field_simp
      linear_combination ht
    have hu : (1 + 4 * t) / 3 ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
      exact ht0 hs.symm
    rw [← hs, ← pow_mul, show 2 * n = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hu
  have hl := derivatives (n := n) (G := (1 : (ZMod p)[X])) (H := 16 * X * (1 - X))
    (u := 0) (v := 2 - 4 * X) (by
      intro k hk
      rw [← shift_zero_eq, δ_term (g := 0) (h := 2 - 4 * X) (by simp [δ])
        (by simp [δ, q]; ring) hk]
      ring)
  have hm := derivatives (n := n) (G := (X : (ZMod p)[X])) (H := -(1 - X) ^ 2)
    (u := 2 * (n : (ZMod p)[X]) * (1 - X)) (v := -2 * (1 + X)) (by
      intro k hk
      rw [← shift_zero_eq, δ_term (g := 2 * (1 - X)) (h := -4 * X)
        (by simp [δ, q]; ring) (by simp [δ, q, sq]; ring) hk]
      ring)
  rw [← left] at hl
  rw [← mid, ← mod_prime (by omega) hn] at hm
  intro hz
  apply regular_unique (by omega) hn (mul_ne_zero (mul_ne_zero h2 ht0) ht1) hz
  all_goals
    have h := congrArg (eval t) (hl.1.symm.trans hm.1)
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_ofNat, eval_one, eval_neg,
      special_moment ht he, hz, mul_zero, zero_add] at h
    have h₁ : eval t (moment n 1 (16 * X * (1 - X)) 1) = 0 := by
      apply (mul_ne_zero h2 ht2).isUnit.mul_left_cancel
      linear_combination h
  · rw [hl.1, eval_add, eval_mul, eval_mul, hz, h₁]
    ring
  · have hh := congrArg (eval t) (hl.2.symm.trans hm.2)
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_ofNat, eval_one, eval_neg, eval_pow,
      special_moment ht he, hz, h₁, mul_zero, zero_add] at hh
    have h₂ : eval t (moment n 1 (16 * X * (1 - X)) 2) = 0 := by
      apply (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) h3)
        (mul_ne_zero ht0 ht2)).isUnit.mul_left_cancel
      linear_combination -hh
    rw [hl.2, eval_add, eval_add, eval_mul, eval_mul, eval_mul, hz, h₁, h₂]
    ring

-- At either root of 16t² = t - 1, the middle and right substitutions simplify.
private lemma special_value (hp : 7 < p) (hn : 2 * n + 1 = p) {t : ZMod (p ^ 3)}
    (ht : 16 * t ^ 2 = t - 1) :
    eval t (left n) = eval (0 : ZMod (p ^ 3)) (series n 1 256) := by
  have hm : eval t (mid n) = t ^ n * eval t (left n) := by
    rw [mid, left, series, series, eval_finsetSum, eval_finsetSum, mul_sum]
    exact sum_congr rfl fun k hk => special_term ht (Nat.le_of_lt_succ (mem_range.mp hk))
  have hr : eval t (right n) = (t ^ 2) ^ n * eval (0 : ZMod (p ^ 3)) (series n 1 256) := by
    rw [right, series, series, eval_finsetSum, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have h : 16 * (t - 1) = 256 * t ^ 2 := by linear_combination -16 * ht
    simp only [term, eval_mul, eval_pow, eval_X, eval_one, eval_sub, eval_ofNat, eval_natCast,
      h, one_pow]
    rw [mul_pow 256, show (t ^ 2) ^ n = (t ^ 2) ^ (n - k) * (t ^ 2) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk']]
    ring
  have ht' : 16 * reduce p t ^ 2 = reduce p t - 1 := by
    simpa only [map_mul, map_ofNat, map_pow, map_sub, map_one] using congrArg (reduce p) ht
  have hu : IsUnit t := by
    apply lift_unit
    intro h
    simp [h] at ht'
  have hv : IsUnit (eval t (left n)) := by
    apply lift_unit
    rw [← eval_map_apply, left, map_series, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X]
    exact nonvanishing hp hn ht'
  have he := congrArg (eval t) (product_identity (by omega) hn)
  rw [eval_mul, eval_mul, hm, hr] at he
  apply (((hu.pow 2).pow n).mul hv).mul_left_cancel
  rw [← pow_mul, mul_comm 2 n, pow_mul] at he ⊢
  linear_combination he

private lemma square_neg_seven (hp : 7 < p) (hr : p % 7 ∈ ({1, 2, 4} : Set ℕ)) :
    ∃ s : ZMod p, s ^ 2 = -7 := by
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using small_ne 7 (by decide) hp
  have h2 : p ≠ 2 := by omega
  have hp' := (Fact.out (p := p.Prime)).odd_of_ne_two h2
  let primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity' (q := 7) h2 (by decide)
  have hs : legendreSym 7 p = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rw [legendreSym.mod, ← Int.natCast_mod]
    rcases hr with h | h | h <;> rw [h, legendreSym.eq_one_iff' 7 (by decide)]
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
  have he : legendreSym p (-7) = 1 := by
    refine Eq.trans ?_ hs
    rw [show (-7 : ℤ) = -1 * (7 : ℕ) by decide, legendreSym.mul, legendreSym.at_neg_one h2,
      ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hp'), hqr, mul_comm (p / 2), pow_mul]
    rw [show (-1 : ℤ) ^ (7 / 2) = -1 by decide]
  obtain ⟨s, hs'⟩ := (legendreSym.eq_one_iff p (a := -7) (by simpa using h7)).mp he
  exact ⟨s, by simpa [sq] using hs'.symm⟩

private lemma cube_zero {x : ZMod (p ^ 3)} (hx : reduce p x = 0) : x ^ 3 = 0 := by
  have h : p ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (reduce p), ZMod.natCast_zmod_val, hx]
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd h 3

-- Correct a lift x by the first two terms in the error d = x² + 7. The remainder
-- contains d³ and hence vanishes modulo the cube of the prime.
private lemma lift_root (hp : 7 < p) (hr : p % 7 ∈ ({1, 2, 4} : Set ℕ)) :
    ∃ s : ZMod (p ^ 3), s ^ 2 = -7 ∧ IsUnit s := by
  obtain ⟨r, hr'⟩ := square_neg_seven hp hr
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using small_ne 7 (by decide) hp
  have hr0 : r ≠ 0 := by
    intro h
    simp [h, h7] at hr'
  let x : ZMod (p ^ 3) := r.val
  have hx : reduce p x = r := by
    unfold x
    rw [map_natCast, ZMod.natCast_zmod_val]
  let d := x ^ 2 + 7
  have hd : reduce p d = 0 := by simp only [d, map_add, map_ofNat, map_pow, hx, hr', neg_add_cancel]
  let u := (2 * x)⁻¹
  have hu : 2 * x * u = 1 :=
    ZMod.mul_inv_of_unit _ ((two_unit (by omega)).mul (lift_unit (hx ▸ hr0)))
  refine ⟨x - d * u - d ^ 2 * u ^ 3, ?_, lift_unit ?_⟩
  · have he : x ^ 2 + 7 = d := rfl
    linear_combination he - (d + d ^ 2 * u ^ 2) * hu + (2 * u ^ 4 + d * u ^ 6) * cube_zero hd
  · simpa only [map_sub, map_mul, map_pow, hd, zero_mul, zero_pow (by decide : 2 ≠ 0),
      sub_zero, hx] using hr0

private lemma characteristic_roots (hp : 7 < p) (hr : p % 7 ∈ ({1, 2, 4} : Set ℕ)) :
    ∃ u v : ZMod (p ^ 3), u ^ 2 = 5 * u - 8 ∧ v ^ 2 = 5 * v - 8 ∧ IsUnit (u - v) := by
  obtain ⟨s, hs, hs'⟩ := lift_root hp hr
  have h2 := two_unit (show 2 < p by omega)
  let u := (5 + s) * (2 : ZMod (p ^ 3))⁻¹
  have hu : 2 * u = 5 + s := by
    unfold u
    rw [mul_left_comm, ZMod.mul_inv_of_unit _ h2, mul_one]
  refine ⟨u, 5 - u, ?_, ?_, ?_⟩
  · apply (h2.pow 2).mul_left_cancel
    linear_combination (2 * u - 5 + s) * hu + hs
  · apply (h2.pow 2).mul_left_cancel
    linear_combination (2 * u - 5 + s) * hu + hs
  · rw [show u - (5 - u) = s by linear_combination hu]
    exact hs'

-- The substitution 16t = 8 - 3u sends the characteristic roots to the two
-- special arguments and turns the polynomial weight into u^4 / (-4096).
private lemma argument (hp : 2 < p) {u : ZMod (p ^ 3)} (hu : u ^ 2 = 5 * u - 8) :
    ∃ t : ZMod (p ^ 3), 16 * t ^ 2 = t - 1 ∧ -256 * t * (1 - t) = u ^ 4 := by
  have h16 : IsUnit (16 : ZMod (p ^ 3)) := by
    rw [show (16 : ZMod (p ^ 3)) = 2 ^ 4 by ring]
    exact (two_unit hp).pow _
  let t := (8 - 3 * u) * (16 : ZMod (p ^ 3))⁻¹
  have ht : 16 * t = 8 - 3 * u := by
    unfold t
    rw [mul_left_comm, ZMod.mul_inv_of_unit _ h16, mul_one]
  refine ⟨t, h16.mul_left_cancel ?_, ?_⟩
  · linear_combination (16 * t + 7 - 3 * u) * ht + 9 * hu
  · linear_combination (16 * t - 8 - 3 * u) * ht - (u ^ 2 + 5 * u + 8) * hu

private def rootTerm (p : ℕ) (u : ZMod (p ^ 3)) (k : ℕ) :=
  u ^ (4 * k) * (Nat.centralBinom k : ZMod (p ^ 3)) ^ 3 *
    (((-4096 : ℤ) : ZMod (p ^ 3)) ^ k)⁻¹

private lemma eval_term (hp : 2 < p) {u t : ZMod (p ^ 3)} (hu : -256 * t * (1 - t) = u ^ 4)
    {k : ℕ} (hk : k ≤ n) :
    eval t (term n k 1 (16 * X * (1 - X))) = 256 ^ n * rootTerm p u k := by
  let d : ZMod (p ^ 3) := (-4096 : ℤ)
  have hd : 16 * t * (1 - t) * d = 256 * u ^ 4 := by
    unfold d
    push_cast
    linear_combination 256 * hu
  have hinv : (d ^ k)⁻¹ * d ^ k = 1 :=
    ZMod.inv_mul_of_unit _ (denominator_isUnit p 3 k Fact.out (by omega))
  apply (denominator_isUnit p 3 k Fact.out (by omega)).mul_right_cancel
  simp only [term, eval_mul, eval_pow, eval_natCast, eval_ofNat, eval_one, one_pow, mul_one,
    eval_X, eval_sub, rootTerm]
  rw [← mul_assoc, mul_assoc _ ((16 * t * (1 - t)) ^ k), ← mul_pow, hd, mul_pow,
    mul_assoc _ ((d ^ k)⁻¹), hinv, mul_one, pow_mul,
    show (256 : ZMod (p ^ 3)) ^ n = 256 ^ (n - k) * 256 ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk]]
  ring

private lemma root_sum (hp : 7 < p) (hn : 2 * n + 1 = p) {u : ZMod (p ^ 3)}
    (hu : u ^ 2 = 5 * u - 8) :
    256 ^ n * ∑ k ∈ range p, rootTerm p u k =
      eval (0 : ZMod (p ^ 3)) (series n 1 256) := by
  obtain ⟨t, ht, he⟩ := argument (by omega) hu
  have tail : ∑ k ∈ range (n + 1), rootTerm p u k = ∑ k ∈ range p, rootTerm p u k := by
    apply sum_subset (range_mono (by omega))
    intro k hk hk'
    simp only [mem_range] at hk hk'
    have hd : p ∣ Nat.centralBinom k := by
      rw [Nat.centralBinom, two_mul]
      exact (Fact.out (p := p.Prime)).dvd_choose_add hk hk (by omega)
    have hz : (Nat.centralBinom k : ZMod (p ^ 3)) ^ 3 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd hd 3
    rw [rootTerm, hz, mul_zero, zero_mul]
  rw [← tail, ← special_value hp hn ht, left, series, eval_finsetSum, mul_sum]
  exact sum_congr rfl fun k hk =>
    (eval_term (by omega) he (Nat.le_of_lt_succ (mem_range.mp hk))).symm

private lemma recurrence {u v : R} (hu : u ^ 2 = 5 * u - 8) (hv : v ^ 2 = 5 * v - 8)
    (k : ℕ) : (u - v) * (a k : R) = u ^ k - v ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [a]
  | one => simp [a]
  | more k ih ih' =>
    rw [a, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat,
      pow_add, pow_add, hu, hv]
    rw [pow_succ, pow_succ] at ih'
    linear_combination 5 * ih' - 8 * ih

end

/-- Zhi-Wei Sun, March 13, 2013: the separate modulo-cube claim in the three specified residue
classes: for every odd prime p ≡ 1, 2 or 4 (mod 7), `modularSum p 3 = 0`, that is, the same sum is ≡
0 (mod p³).

Moved from `OpenConjectures/NumberTheory/OeisA190969`. -/
public theorem cubeModulusCongruence_holds : cubeModulusCongruence
    := by
  intro p hp hodd hr
  let prime : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hp.odd_of_ne_two hodd
  have hp7 : 7 < p := by
    have := hp.two_le
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    omega
  obtain ⟨u, v, hu, hv, huv⟩ := characteristic_roots hp7 hr
  have he := (scale_unit (two_unit (by omega : 2 < p)) n).mul_left_cancel
    ((root_sum hp7 hn.symm hu).trans (root_sum hp7 hn.symm hv).symm)
  apply huv.mul_left_cancel
  rw [mul_zero, ← sub_eq_zero.mpr he, modularSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_assoc, recurrence hu hv, rootTerm, rootTerm, Nat.centralBinom]
  ring

end MathlibExt.NumberTheory.OeisA190969Wanted
