/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tracking finite noisy orbits of a real affine contraction

An exact orbit can start on either side of the first observation. Each observation restricts
the starting point to an interval, so feasibility is governed by pairwise consistency rather
than just by summing the one-step errors from a fixed start.
-/

public section

open Function Set

namespace Real

private lemma affine_orbit_formula {k b : ℝ} (hk : k < 1) (x : ℝ) (n : ℕ) :
    (fun y : ℝ ↦ k * y + b)^[n] x = b / (1 - k) + k ^ n * (x - b / (1 - k)) := by
  have he := div_mul_cancel₀ b (sub_pos.mpr hk).ne'
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ]; nlinarith only [he]

/-- **Pairwise consistency test for tracking a finite affine orbit.**
Set $F(x)=kx+b$ with $0<k<1$, and let $u_0,\dots,u_N$ be real observations. One exact orbit
stays within $R$ of every observation if and only if for all $i,d\ge0$ with $i+d\le N$,
$|u_{i+d}-F^d(u_i)|\le R(1+k^d)$. Its starting point need not be $u_0$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.4(a,b), p. 299,
https://www.jirka.org/ra/, asks for contractivity and the unique fixed point of the affine
map, not for an orbit tracking noisy data. -/
theorem affine_orbit_tracking_iff {k : ℝ} (hk : 0 < k) (h1 : k < 1) (b : ℝ) (N : ℕ)
    (u : ℕ → ℝ) (R : ℝ) :
    (∃ x : ℝ, ∀ n ≤ N, |u n - (fun y : ℝ ↦ k * y + b)^[n] x| ≤ R) ↔
      ∀ i d : ℕ, i + d ≤ N → |u (i + d) - (fun y : ℝ ↦ k * y + b)^[d] (u i)| ≤ R * (1 + k ^ d) := by
  let p := b / (1 - k)
  let l (i : ℕ) := (u i - p - R) / k ^ i
  let h (i : ℕ) := (u i - p + R) / k ^ i
  have window (x : ℝ) (i : ℕ) : |u i - (fun y : ℝ ↦ k * y + b)^[i] x| ≤ R ↔
      l i ≤ x - p ∧ x - p ≤ h i := by
    rw [affine_orbit_formula h1, abs_le]
    dsimp only [l, h, p]
    rw [div_le_iff₀ (pow_pos hk i), le_div_iff₀ (pow_pos hk i)]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have cross (i d : ℕ) : |u (i + d) - (fun y : ℝ ↦ k * y + b)^[d] (u i)| ≤ R * (1 + k ^ d) ↔
      l i ≤ h (i + d) ∧ l (i + d) ≤ h i := by
    rw [affine_orbit_formula h1, abs_le]
    dsimp only [l, h, p]
    simp only [pow_add, mul_comm (k ^ i) (k ^ d), div_mul_eq_div_div,
      div_le_div_iff_of_pos_right (pow_pos hk i), div_le_iff₀ (pow_pos hk d),
      le_div_iff₀ (pow_pos hk d)]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨x, hx⟩ i d hid
    have hi := (window x i).mp (hx i (by omega))
    have hj := (window x (i + d)).mp (hx _ hid)
    exact (cross i d).mpr ⟨hi.1.trans hj.2, hj.1.trans hi.2⟩
  · intro hc
    have compat (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) : l i ≤ h j := by
      rcases le_total i j with hij | hji
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
        exact ((cross i d).mp (hc i d hj)).1
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
        exact ((cross j d).mp (hc j d hi)).2
    let s := l '' Iic N
    have hne : s.Nonempty := nonempty_Iic.image l
    refine ⟨p + sSup s, fun i hi ↦ (window _ _).mpr ?_⟩
    rw [add_sub_cancel_left]
    refine ⟨le_csSup ((finite_Iic N).image l).bddAbove (mem_image_of_mem _ hi), csSup_le hne ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact compat j i hj hi

/-- **Sharp worst-case error for tracking an affine contraction over a finite horizon.**
Let $0<k<1$, $F(x)=kx+b$, and $\delta\ge0$. Among error bounds that guarantee that every
trace with $|u_{i+1}-F(u_i)|\le\delta$ for $i<N$ can be tracked throughout steps $0$ through
$N$ by some exact orbit, the least is $\delta(1-k^N)/((1-k)(1+k^N))$. The exact initial
point is free and the error at step zero is included.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.4(a,b), p. 299,
https://www.jirka.org/ra/, poses the noiseless affine contraction and fixed-point questions;
the finite-horizon optimum is additional. -/
theorem isLeast_affine_orbit_tracking_error {k δ : ℝ} (hk : 0 < k) (h1 : k < 1) (hδ : 0 ≤ δ)
    (b : ℝ) (N : ℕ) :
    IsLeast {R : ℝ | ∀ u : ℕ → ℝ, (∀ i < N, |u (i + 1) - (k * u i + b)| ≤ δ) →
      ∃ x : ℝ, ∀ n ≤ N, |u n - (fun y : ℝ ↦ k * y + b)^[n] x| ≤ R}
      (δ / (1 - k) * (1 - k ^ N) / (1 + k ^ N)) := by
  let a := δ / (1 - k)
  let p := b / (1 - k)
  have ha : 0 ≤ a := div_nonneg hδ (sub_pos.mpr h1).le
  have he : a * (1 - k) = δ := div_mul_cancel₀ _ (sub_pos.mpr h1).ne'
  have hp : p * (1 - k) = b := div_mul_cancel₀ _ (sub_pos.mpr h1).ne'
  have hden (d : ℕ) : 0 < 1 + k ^ d := by positivity
  constructor
  · intro u hu
    apply (affine_orbit_tracking_iff hk h1 b N u _).mpr
    intro i d hid
    have gap (j : ℕ) (hj : i + j ≤ N) :
        |u (i + j) - (fun y : ℝ ↦ k * y + b)^[j] (u i)| ≤ a * (1 - k ^ j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := hu (i + j) (by omega)
        let z := (fun y : ℝ ↦ k * y + b)^[j] (u i)
        rw [iterate_succ_apply']
        change |u (i + j + 1) - (k * z + b)| ≤ _
        calc
          _ ≤ |u (i+j+1) - (k * u (i+j) + b)| + |(k * u (i+j) + b) - (k * z + b)| :=
            abs_sub_le _ _ _
          _ = |u (i+j+1) - (k * u (i+j) + b)| + k * |u (i+j) - z| := by
            rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hk]
          _ ≤ δ + k * (a * (1 - k ^ j)) :=
            add_le_add hstep (mul_le_mul_of_nonneg_left (ih (by omega)) hk.le)
          _ = _ := by rw [pow_succ]; nlinarith only [he]
    refine (gap d hid).trans ?_
    have hdN := pow_le_pow_of_le_one hk.le h1.le (show d ≤ N by omega)
    change a * (1 - k ^ d) ≤ a * (1 - k ^ N) / (1 + k ^ N) * (1 + k ^ d)
    rw [← div_le_iff₀ (hden d), div_le_div_iff₀ (hden d) (hden N)]
    nlinarith only [mul_le_mul_of_nonneg_left hdN ha]
  · intro R hR
    have hstep (i : ℕ) (_ : i < N) : |(p+a) - (k * (p+a) + b)| ≤ δ := by
      rw [show (p+a) - (k * (p+a) + b) = δ by nlinarith only [he, hp], abs_of_nonneg hδ]
    obtain ⟨x, hx⟩ := hR (fun _ ↦ p + a) hstep
    have H := (affine_orbit_tracking_iff hk h1 b N (fun _ ↦ p + a) R).mp ⟨x, hx⟩ 0 N (by simp)
    rw [affine_orbit_formula h1] at H
    change |p + a - (p + k ^ N * (p + a - p))| ≤ _ at H
    have hpow := pow_le_one₀ (n := N) hk.le h1.le
    have hs : p + a - (p + k ^ N * (p + a - p)) = a * (1 - k ^ N) := by ring
    rw [hs, abs_of_nonneg (mul_nonneg ha (sub_nonneg.mpr hpow))] at H
    exact (div_le_iff₀ (hden N)).mpr H

end Real
