/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

private lemma exit_harmonic (N : ℕ) (hN : 0 < N) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (h : ℕ → ℝ) (zero : h 0 = 0)
    (step : ∀ j, j + 2 ≤ N → h (j + 1) = (1 - p) * h j + p * h (j + 2)) (i : ℕ) (hi : i ≤ N) :
    h i = h N * (∑ j ∈ range i, ((1-p)/p)^j) / (∑ j ∈ range N, ((1-p)/p)^j) := by
  let r := (1-p)/p
  have hr : 0 < r := div_pos (sub_pos.mpr hq) hp
  have diff (j : ℕ) (hj : j+1 ≤ N) : h (j+1)-h j = r^j * h 1 := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      have old := ih (by omega); have next := step j (by omega)
      have e : h (j+2)-h (j+1) = r*(h (j+1)-h j) := by
        dsimp only [r]; field_simp [hp.ne']; linarith only [next]
      rw [e,old,pow_succ]; ring
  have total (n : ℕ) (hn : n ≤ N) : h n = (∑ j ∈ range n, r^j)*h 1 := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [sum_range_succ,add_mul,←ih (by omega),←diff n hn]; ring
  have nz : 0 < ∑ j ∈ range N, r^j := sum_pos (fun j _ => pow_pos hr j)
    ⟨0,mem_range.mpr hN⟩
  change h i = h N * _ / (∑ j ∈ range N, r^j)
  rw [total i hi,total N le_rfl]; field_simp [nz.ne']; ring

/-- **Two absorbing boundaries fix both error and duration of a sequential coin test.**
Let $N>0$ and $p\in(0,1)$, and let arrays $H,T$ satisfy $H(0)=T(0)=T(N)=0$, $H(N)=1$ and, at
every interior state, $H(j)=(1-p)H(j-1)+pH(j+1)$ and $T(j)=1+(1-p)T(j-1)+pT(j+1)$. Then for
$0\le i\le N$, $H(i)$ is the ratio of the first $i$ terms to the first $N$ terms of the geometric
series with ratio $(1-p)/p$, and $T(i)=(NH(i)-i)/(2p-1)$ when $2p\ne1$, $T(i)=i(N-i)$ when $2p=1$.
For the unit-step walk with independent steps of upward probability $p$, these are the
upper-hit probability and the expected duration. For a sequential test of i.i.d. tosses under
each hypothesis, with distinct complementary head probabilities in $(0,1)$, using the
log-likelihood ratio, a
head and a tail change the log-likelihood score by opposite nonzero amounts, so after scaling
by that step magnitude the score is such a walk.

Source: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§16.3,
pp. 319–324)][polyanskiy2024itbook]. The book develops sequential testing. The finite lattice
boundary formulas here solve the first-step equations rather than invoking an asymptotic bound. -/
public theorem sequential_exit_tilt (N : ℕ) (hN : 0 < N) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (H T : ℕ → ℝ) (h0 : H 0 = 0) (h1 : H N = 1) (t0 : T 0 = 0) (t1 : T N = 0)
    (prob : ∀ j, j + 2 ≤ N → H (j + 1) = (1 - p) * H j + p * H (j + 2))
    (cost : ∀ j, j + 2 ≤ N → T (j + 1) = 1 + (1 - p) * T j + p * T (j + 2)) (i : ℕ) (hi : i ≤ N) :
    H i = (∑ j ∈ range i, ((1-p)/p)^j) / (∑ j ∈ range N, ((1-p)/p)^j) ∧
      T i = if 2*p=1 then (i:ℝ)*((N:ℝ)-i) else ((N:ℝ)*H i-i)/(2*p-1) := by
  have hit := exit_harmonic N hN p hp hq H h0 prob i hi; rw [h1,one_mul] at hit
  refine ⟨hit,?_⟩
  by_cases fair : 2*p=1
  · rw [ite_eq_left fair]; let F := fun j : ℕ => T j - (j:ℝ)*((N:ℝ)-j)
    have z : F 0 = 0 := by simp [F,t0]
    have eq j (hj : j+2 ≤ N) : F (j+1) = (1-p)*F j+p*F (j+2) := by
      have half : p=1/2 := by linarith only [fair]
      dsimp only [F]; rw [cost j hj,half]; push_cast; ring
    have e := exit_harmonic N hN p hp hq F z eq i hi
    have last : F N = 0 := by simp [F,t1]
    rw [last,zero_mul,zero_div] at e; exact sub_eq_zero.mp e
  · rw [ite_eq_right fair]; let F := fun j : ℕ => (2*p-1)*T j + j
    have z : F 0 = 0 := by simp [F,t0]
    have eq j (hj : j+2 ≤ N) : F (j+1) = (1-p)*F j+p*F (j+2) := by
      dsimp only [F]; rw [cost j hj]; push_cast; ring
    have e := exit_harmonic N hN p hp hq F z eq i hi
    have last : F N = N := by simp [F,t1]
    rw [last,mul_div_assoc,←hit] at e; dsimp only [F] at e
    apply (eq_div_iff (sub_ne_zero.mpr fair)).mpr; linarith only [e]

end InformationTheory
