/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth moments of expander walks

After the first group of steps, square the function and split it into its constant part and
its mean-zero remainder. Spectral contraction controls the former through the first group of
steps and the latter through the second group.
-/

public section

namespace MathlibExt.Combinatorics.RotationMap

open Finset Function
open scoped BigOperators

variable {V L : Type*} [Fintype V] [Fintype L]

private theorem centered_sq {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (𝔼 a, (f a - (𝔼 i, f i)) ^ 2) = (𝔼 a, f a ^ 2) - (𝔼 i, f i) ^ 2 := by
  let m := 𝔼 i, f i
  change (𝔼 a, (f a - m) ^ 2) = (𝔼 a, f a ^ 2) - m ^ 2
  have h (a : A) : (f a - m) ^ 2 = f a ^ 2 - (2 * m) * f a + m ^ 2 := by ring
  simp_rw [h, expect_add_distrib, expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  change _ - (2 * m) * m + m ^ 2 = _
  ring

private theorem sq_mean_le {A : Type*} [Fintype A] (f : A → ℝ) :
    (𝔼 a, f a) ^ 2 ≤ 𝔼 a, f a ^ 2 := by
  simpa only [Fintype.expect_eq_sum_div_card, card_univ] using
    (sum_div_card_sq_le_sum_sq_div_card (s := (univ : Finset A)) (f := f))

variable [Nonempty L] (G : RotationMap V L)

omit [Fintype V] [Nonempty L] in
private theorem step_as_mean (f : V → ℝ) (v : V) :
    G.normalizedWalk f v = 𝔼 i : L, f (G.rot (v, i)).1 := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]; rfl

private theorem iter_mean (f : V → ℝ) (k : ℕ) :
    (𝔼 v, (G.normalizedWalk^[k] f) v) = 𝔼 v, f v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', G.expect_normalizedWalk, ih]

omit [Fintype V] in
private theorem iter_shift (f : V → ℝ) (m : ℝ) (k : ℕ) :
    G.normalizedWalk^[k] (fun v ↦ f v - m) = fun v ↦ (G.normalizedWalk^[k] f) v - m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    funext v
    simp only [step_as_mean, expect_sub_distrib, Fintype.expect_const]

omit [Fintype V] [Nonempty L] in
private theorem iter_square (f : V → ℝ) (k : ℕ) (v : V) :
    ((G.normalizedWalk^[k] f) v) ^ 2 ≤ (G.normalizedWalk^[k] (fun x ↦ f x ^ 2)) v := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', step_as_mean, step_as_mean]
    exact (sq_mean_le _).trans (expect_le_expect fun i _ ↦ ih (G.rot (v, i)).1)

private theorem fourth_contract (f : V → ℝ) (k : ℕ) :
    (𝔼 v, ((G.normalizedWalk^[k] f) v) ^ 4) ≤ 𝔼 v, f v ^ 4 := by
  have polys (x : ℝ) : x ^ 4 = (x ^ 2) ^ 2 := by ring
  simp_rw [polys]
  rw [← iter_mean G (fun v ↦ (f v ^ 2) ^ 2) k]
  apply expect_le_expect
  intro v _
  have h := iter_square G f k v
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans (iter_square G (fun x ↦ f x ^ 2) k v)

private theorem iter_spectral (f : V → ℝ) (hf : (𝔼 v, f v) = 0) (k : ℕ) :
    (𝔼 v, ((G.normalizedWalk^[k] f) v) ^ 2) ≤ G.walkLambda ^ (2 * k) * (𝔼 v, f v ^ 2) := by
  rw [pow_mul]
  apply le_geom (u := fun j ↦ 𝔼 v, ((G.normalizedWalk^[j] f) v) ^ 2) (sq_nonneg _) k
  intro j _
  rw [iterate_succ_apply']
  exact G.walkLambda_isLeast.1.2 _ ((iter_mean G f j).trans hf)

private theorem iter_second [Nonempty V] (h : V → ℝ) (k : ℕ) :
    (𝔼 v, ((G.normalizedWalk^[k] h) v) ^ 2) ≤
      (𝔼 v, h v) ^ 2 + G.walkLambda ^ (2 * k) * (𝔼 v, h v ^ 2) := by
  let m := 𝔼 v, h v
  have hz : (𝔼 v, (h v - m)) = 0 := by rw [expect_sub_distrib, Fintype.expect_const, sub_self]
  have hs := iter_spectral G (fun v ↦ h v - m) hz k
  rw [iter_shift, centered_sq h] at hs
  have hvar := centered_sq (G.normalizedWalk^[k] h)
  rw [iter_mean] at hvar
  change (𝔼 v, ((G.normalizedWalk^[k] h) v - m) ^ 2) = _ at hvar
  rw [hvar] at hs
  have hn := mul_nonneg (pow_nonneg G.walkLambda_mem_unitInterval.1 (2 * k)) (sq_nonneg m)
  dsimp only [m] at hn
  linarith only [hs, hn]

private theorem two_time [Nonempty V] (f : V → ℝ) (hf : (𝔼 v, f v) = 0) (s t : ℕ) :
    (𝔼 v, ((G.normalizedWalk^[s + t] f) v) ^ 4) ≤
      (G.walkLambda ^ (4 * s) + G.walkLambda ^ (2 * t)) * (𝔼 v, f v ^ 4) := by
  let g := G.normalizedWalk^[s] f
  have hsplit : G.normalizedWalk^[s + t] f = G.normalizedWalk^[t] g := by
    rw [Nat.add_comm, iterate_add_apply]
  have hfirst := iter_spectral G f hf s
  have hsquare := pow_le_pow_left₀ (expect_nonneg (fun _ _ ↦ sq_nonneg _)) hfirst 2
  have hj := sq_mean_le (fun v ↦ f v ^ 2)
  have hc := fourth_contract G f s
  have ht := iter_second G (fun v ↦ g v ^ 2) t
  have hpow (v : ℝ) : (v ^ 2) ^ 2 = v ^ 4 := by ring
  simp only [hpow] at ht hj
  have h0 := pow_nonneg G.walkLambda_mem_unitInterval.1 (2 * t)
  have h1 := pow_nonneg G.walkLambda_mem_unitInterval.1 (4 * s)
  have mean_bound : (𝔼 v, g v ^ 2) ^ 2 ≤ G.walkLambda ^ (4 * s) * (𝔼 v, f v ^ 4) := by
    rw [mul_pow, ← pow_mul, show 2 * s * 2 = 4 * s by omega] at hsquare
    exact hsquare.trans (mul_le_mul_of_nonneg_left hj h1)
  rw [hsplit]
  calc
    _ ≤ 𝔼 v, ((G.normalizedWalk^[t] (fun x ↦ g x ^ 2)) v) ^ 2 := by
      apply expect_le_expect
      intro v _
      rw [← hpow]
      exact pow_le_pow_left₀ (sq_nonneg _) (iter_square G g t v) 2
    _ ≤ _ := ht.trans (by
      change _ ≤ (G.walkLambda ^ (4 * s) + G.walkLambda ^ (2 * t)) * _
      have hc' := mul_le_mul_of_nonneg_left hc h0
      change G.walkLambda ^ (2 * t) * (𝔼 v, g v ^ 4) ≤ _ at hc'
      linarith only [mean_bound, hc'])

omit [Nonempty L] in
/-- **Fourth-moment decay for expander walks.** Let $W$ be the normalized walk of a finite
regular multigraph (the zero operator in degree zero). Let $\lambda$ be its absolute spectral
expansion. Write $\mathbb E$ for the vertex average, taken as zero when the vertex set is empty.
For a mean-zero real function $f$ and nonnegative integers $s,t$, the fourth moment of
$W^{s+t}f$ is at most
$(\lambda^{4s}+\lambda^{2t})\mathbb{E}[f^4]$. At time $2t$ it is at most
$2\lambda^{2t}\mathbb{E}[f^4]$. For any real $f$, even without centering, applying $W$ cannot
increase its fourth moment.

Source: D. Rudolf, *Explicit error bounds for Markov chain Monte Carlo*,
[§2.1, Lemma 2.6, p. 15](https://arxiv.org/pdf/1108.3201v2#page=15), gives one-step
$L^4$ contraction for a transition matrix with a stationary distribution. The two decay bounds
for mean-zero functions and the cases of zero degree or no vertices are not stated there and are
proved here. -/
theorem expanderWalk_fourth_moment (f : V → ℝ) :
    ((𝔼 v, (G.normalizedWalk f v) ^ 4) ≤ 𝔼 v, f v ^ 4) ∧
    ((𝔼 v, f v) = 0 →
      (∀ s t : ℕ, (𝔼 v, ((G.normalizedWalk^[s + t] f) v) ^ 4) ≤
        (G.walkLambda ^ (4 * s) + G.walkLambda ^ (2 * t)) * (𝔼 v, f v ^ 4)) ∧
      ∀ t : ℕ, (𝔼 v, ((G.normalizedWalk^[2 * t] f) v) ^ 4) ≤
        2 * G.walkLambda ^ (2 * t) * (𝔼 v, f v ^ 4)) := by
  rcases isEmpty_or_nonempty V with h | h
  · simp
  have hpos : 0 ≤ 𝔼 v, f v ^ 4 := expect_nonneg fun _ _ ↦ by positivity
  rcases isEmpty_or_nonempty L with hL | hL
  · have hzero (g : V → ℝ) : G.normalizedWalk g = 0 := by ext; simp [normalizedWalk]
    have hiter (k : ℕ) : G.normalizedWalk^[k+1] f = 0 := by rw [iterate_succ_apply', hzero]
    have hlam : 0 ≤ G.walkLambda := Real.sInf_nonneg fun _ hc ↦ hc.1
    have hfour {k : ℕ} (hk : k ≠ 0) : (𝔼 v, ((G.normalizedWalk^[k] f) v) ^ 4) = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [hiter]
    rw [hzero]
    refine ⟨by simpa using hpos, fun _ ↦ ⟨?_, ?_⟩⟩
    · intro s t
      by_cases hs : s + t = 0
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hs
        simpa using (show (𝔼 v, f v ^ 4) ≤ (1 + 1) * (𝔼 v, f v ^ 4) by linarith)
      · rw [hfour hs]; positivity
    · intro t
      cases t with
      | zero => simpa using (show (𝔼 v, f v ^ 4) ≤ 2 * (𝔼 v, f v ^ 4) by linarith)
      | succ t => rw [hfour (by omega)]; positivity
  refine ⟨fourth_contract G f 1, fun hf ↦ ⟨two_time G f hf, fun t ↦ ?_⟩⟩
  have h := two_time G f hf t t
  rw [← two_mul] at h
  have hl := pow_le_pow_of_le_one G.walkLambda_mem_unitInterval.1 G.walkLambda_mem_unitInterval.2
    (show 2 * t ≤ 4 * t by omega)
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hl hpos])

end MathlibExt.Combinatorics.RotationMap
