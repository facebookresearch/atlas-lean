/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global continuation of the index-three Lane–Emden equation

Away from the centre, every initial value of the index-three Lane–Emden equation has a
solution on the whole half-line.

## i. Overview

For `r ≥ r₀ > 0` the equation `θ'' + (2/r) θ' + θ³ = 0` is the first-order system

  `θ' = v`,   `v' = -(2/r) v - θ³`,

whose coefficients are regular. Along a solution the energy `E = v²/2 + θ⁴/4` satisfies
`E' = -(2/r) v² ≤ 0`, so `θ` and `v` stay in the box `|θ|, |v| ≤ B` with `B = E(r₀) + 2`.
The proof truncates the field outside this box, solves the truncated system by
Picard–Lindelöf on each `[r₀, r₀ + n + 1]`, glues the pieces by Grönwall uniqueness, and
shows by a barrier argument on `E` that the glued solution never leaves the box, where the
truncated field is the true one.

## ii. Key results

- `LaneEmden3Cont.global_continuation` : for every `r₀ > 0` and data `(θ₀, v₀)` there is a
  solution on `[r₀, ∞)` with `θ r₀ = θ₀`, `v r₀ = v₀`, two-sided derivatives for `r > r₀`,
  right derivatives for `r ≥ r₀`, and `v²/2 + θ⁴/4` never above its value at `r₀`.

## iii. Table of contents

- A. The truncated vector field
- B. Solutions of the truncated system on bounded intervals
- C. The energy
- D. Global continuation

## iv. References

- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of
  Chicago Press (1939), Chapter IV: the Lane–Emden equation.
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University
  (2011), §4.1: polytropic models and the Lane–Emden equation.

The equation is taken from these sources; the continuation argument is written for this
library with Mathlib's `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`,
`ODE_solution_unique` and `image_le_of_deriv_right_lt_deriv_boundary'`.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal

namespace LaneEmden3Cont

/-!

## A. The truncated vector field

-/

/-- Clamp to `[-B, B]`. -/
private noncomputable def clamp (B y : ℝ) : ℝ := max (-B) (min y B)

private lemma clamp_lip (B : ℝ) : LipschitzWith 1 (clamp B) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clamp]
  calc |max (-B) (min x B) - max (-B) (min y B)|
      = |max (min x B) (-B) - max (min y B) (-B)| := by rw [max_comm (-B), max_comm (-B)]
    _ ≤ |min x B - min y B| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |x - y| |B - B| := abs_min_sub_min_le_max _ _ _ _
    _ = |x - y| := by simp

private lemma clamp_abs_le {B : ℝ} (hB : 0 ≤ B) (y : ℝ) : |clamp B y| ≤ B := by
  unfold clamp
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma clamp_of_abs_le {B y : ℝ} (h : |y| ≤ B) : clamp B y = y := by
  unfold clamp
  rw [abs_le] at h
  rw [min_eq_left h.2, max_eq_right h.1]

/-- The truncated vector field. -/
private noncomputable def G (r₀ B t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (clamp B x.2, -(2 / max t r₀) * clamp B x.2 - clamp B x.1 ^ 3)

/-- Lipschitz constant of the truncated field. -/
private noncomputable def K (r₀ B : ℝ) (hr₀ : 0 < r₀) : ℝ≥0 :=
  ⟨1 + 2 / r₀ + 3 * B ^ 2, by positivity⟩

private lemma G_lip {r₀ B : ℝ} (hr₀ : 0 < r₀) (hB : 0 ≤ B) (t : ℝ) :
    LipschitzWith (K r₀ B hr₀) (G r₀ B t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hd1 : |x.1 - y.1| ≤ dist x y := by
    rw [← Real.dist_eq]; exact le_trans (le_max_left _ _) (le_of_eq (Prod.dist_eq).symm)
  have hd2 : |x.2 - y.2| ≤ dist x y := by
    rw [← Real.dist_eq]; exact le_trans (le_max_right _ _) (le_of_eq (Prod.dist_eq).symm)
  have hc2 : |clamp B x.2 - clamp B y.2| ≤ |x.2 - y.2| := by
    have := (clamp_lip B).dist_le_mul x.2 y.2
    simpa [Real.dist_eq] using this
  have hc1 : |clamp B x.1 - clamp B y.1| ≤ |x.1 - y.1| := by
    have := (clamp_lip B).dist_le_mul x.1 y.1
    simpa [Real.dist_eq] using this
  have hcube : |clamp B x.1 ^ 3 - clamp B y.1 ^ 3| ≤ 3 * B ^ 2 * |clamp B x.1 - clamp B y.1| := by
    calc |clamp B x.1 ^ 3 - clamp B y.1 ^ 3|
        ≤ |clamp B x.1 - clamp B y.1| * (3 : ℕ) * max |clamp B x.1| |clamp B y.1| ^ (3 - 1) :=
          abs_pow_sub_pow_le _ _ 3
      _ ≤ |clamp B x.1 - clamp B y.1| * 3 * B ^ 2 := by
          norm_num
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
              (max_le (clamp_abs_le hB x.1) (clamp_abs_le hB y.1)) 2)
            (mul_nonneg (abs_nonneg _) (by norm_num))
      _ = 3 * B ^ 2 * |clamp B x.1 - clamp B y.1| := by ring
  have hm : r₀ ≤ max t r₀ := le_max_right _ _
  have hm0 : 0 < max t r₀ := lt_of_lt_of_le hr₀ hm
  have h2m : 2 / max t r₀ ≤ 2 / r₀ := div_le_div_of_nonneg_left (by norm_num) hr₀ hm
  have h2m0 : 0 ≤ 2 / max t r₀ := div_nonneg (by norm_num) hm0.le
  have hdist0 : 0 ≤ dist x y := dist_nonneg
  have hK : ((K r₀ B hr₀ : ℝ≥0) : ℝ) = 1 + 2 / r₀ + 3 * B ^ 2 := rfl
  rw [hK, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [G]
  apply max_le
  · have : 0 ≤ 2 / r₀ + 3 * B ^ 2 := by positivity
    nlinarith
  · have e : -(2 / max t r₀) * clamp B x.2 - clamp B x.1 ^ 3 -
        (-(2 / max t r₀) * clamp B y.2 - clamp B y.1 ^ 3)
        = (-(2 / max t r₀) * (clamp B x.2 - clamp B y.2)) +
          (-(clamp B x.1 ^ 3 - clamp B y.1 ^ 3)) := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg, abs_mul, abs_neg, abs_of_nonneg h2m0]
    have h1 : 2 / max t r₀ * |clamp B x.2 - clamp B y.2| ≤ 2 / r₀ * dist x y :=
      mul_le_mul h2m (le_trans hc2 hd2) (abs_nonneg _) (by positivity)
    have h2 : 3 * B ^ 2 * |clamp B x.1 - clamp B y.1| ≤ 3 * B ^ 2 * dist x y :=
      mul_le_mul_of_nonneg_left (le_trans hc1 hd1) (by positivity)
    nlinarith

private lemma G_bound {r₀ B : ℝ} (hr₀ : 0 < r₀) (hB : 0 ≤ B) (t : ℝ) (x : ℝ × ℝ) :
    ‖G r₀ B t x‖ ≤ B + 2 * B / r₀ + B ^ 3 := by
  have hc1 := clamp_abs_le hB x.1
  have hc2 := clamp_abs_le hB x.2
  have hm : r₀ ≤ max t r₀ := le_max_right _ _
  have h2m : 2 / max t r₀ ≤ 2 / r₀ := div_le_div_of_nonneg_left (by norm_num) hr₀ hm
  have h2m0 : 0 ≤ 2 / max t r₀ := div_nonneg (by norm_num) (le_trans hr₀.le hm)
  have hcube : |clamp B x.1 ^ 3| ≤ B ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 3
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [G]
  have hB' : 0 ≤ 2 * B / r₀ := by positivity
  apply max_le
  · nlinarith [pow_nonneg hB 3]
  · refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_neg, abs_of_nonneg h2m0]
    have : 2 / max t r₀ * |clamp B x.2| ≤ 2 * B / r₀ := by
      calc 2 / max t r₀ * |clamp B x.2| ≤ 2 / r₀ * B :=
            mul_le_mul h2m hc2 (abs_nonneg _) (by positivity)
        _ = 2 * B / r₀ := by ring
    linarith

private lemma G_cont {r₀ B : ℝ} (hr₀ : 0 < r₀) (x : ℝ × ℝ) : Continuous fun t => G r₀ B t x := by
  unfold G
  refine continuous_const.prodMk ?_
  refine Continuous.sub (Continuous.mul (Continuous.neg ?_) continuous_const) continuous_const
  exact continuous_const.div (continuous_id.max continuous_const)
    (fun t => (lt_of_lt_of_le hr₀ (le_max_right t r₀)).ne')

/-!

## B. Solutions of the truncated system on bounded intervals

-/

/-- Picard–Lindelöf on `[r₀, T]` for the truncated field. -/
private lemma exists_sol {r₀ B : ℝ} (hr₀ : 0 < r₀) (hB : 0 ≤ B) (x₀ : ℝ × ℝ) (T : ℝ) (hT : r₀ ≤ T) :
    ∃ α : ℝ → ℝ × ℝ, α r₀ = x₀ ∧
      ∀ t ∈ Icc r₀ T, HasDerivWithinAt α (G r₀ B t (α t)) (Icc r₀ T) t := by
  have hL0 : 0 ≤ B + 2 * B / r₀ + B ^ 3 := by positivity
  let L : ℝ≥0 := ⟨B + 2 * B / r₀ + B ^ 3, hL0⟩
  let a : ℝ≥0 := ⟨(B + 2 * B / r₀ + B ^ 3) * (T - r₀), mul_nonneg hL0 (by linarith)⟩
  have hPL : IsPicardLindelof (G r₀ B) (⟨r₀, ⟨le_rfl, hT⟩⟩ : Icc r₀ T) x₀ a 0 L (K r₀ B hr₀) :=
    { lipschitzOnWith := fun t _ => (G_lip hr₀ hB t).lipschitzOnWith
      continuousOn := fun x _ => (G_cont hr₀ x).continuousOn
      norm_le := fun t _ x _ => G_bound hr₀ hB t x
      mul_max_le := by
        change (B + 2 * B / r₀ + B ^ 3) * max (T - r₀) (r₀ - r₀) ≤
          ((a : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)
        simp only [sub_self, NNReal.coe_zero, sub_zero]
        rw [max_eq_left (by linarith)]
        rfl }
  obtain ⟨α, h0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h0, hα⟩

private lemma hd_fst {X : ℝ → ℝ × ℝ} {X' : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt X X' s t) : HasDerivWithinAt (fun u => (X u).1) X'.1 s t := by
  have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  exact this

private lemma hd_snd {X : ℝ → ℝ × ℝ} {X' : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt X X' s t) : HasDerivWithinAt (fun u => (X u).2) X'.2 s t := by
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  exact this

private lemma hd_fst' {X : ℝ → ℝ × ℝ} {X' : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt X X' t) : HasDerivAt (fun u => (X u).1) X'.1 t := by
  have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  exact this

private lemma hd_snd' {X : ℝ → ℝ × ℝ} {X' : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt X X' t) : HasDerivAt (fun u => (X u).2) X'.2 t := by
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  exact this

/-!

## C. The energy

-/

/-- The energy `v²/2 + θ⁴/4` of a state `(θ, v)`. -/
private noncomputable def En (p : ℝ × ℝ) : ℝ := p.2 ^ 2 / 2 + p.1 ^ 4 / 4

private lemma En_nonneg (p : ℝ × ℝ) : 0 ≤ En p := by unfold En; positivity

private lemma box_of_En {B : ℝ} (hB : 0 ≤ B) {p : ℝ × ℝ}
    (h : En p < min (B ^ 2 / 2) (B ^ 4 / 4)) : |p.1| ≤ B ∧ |p.2| ≤ B := by
  unfold En at h
  have h1 := lt_of_lt_of_le h (min_le_left _ _)
  have h2 := lt_of_lt_of_le h (min_le_right _ _)
  have hv : p.2 ^ 2 < B ^ 2 := by nlinarith [pow_nonneg (sq_nonneg p.1) 2, sq_nonneg p.1]
  have hθ4 : (p.1 ^ 2) ^ 2 < (B ^ 2) ^ 2 := by nlinarith [sq_nonneg p.2]
  have hθ2 : p.1 ^ 2 < B ^ 2 := by
    have := abs_lt_of_sq_lt_sq hθ4 (by positivity)
    rwa [abs_of_nonneg (sq_nonneg _)] at this
  exact ⟨(abs_lt_of_sq_lt_sq hθ2 hB).le, (abs_lt_of_sq_lt_sq hv hB).le⟩

/-- Chain rule for the energy: if `X` has derivative `X'` at `t` within `s`, then
`u ↦ En (X u)` has derivative `(X t).2 * X'.2 + (X t).1 ^ 3 * X'.1` at `t` within `s`. -/
private lemma En_hasDerivWithinAt {X : ℝ → ℝ × ℝ} {X' : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt X X' s t) :
    HasDerivWithinAt (fun u => En (X u)) ((X t).2 * X'.2 + (X t).1 ^ 3 * X'.1) s t := by
  have h1 := hd_fst h
  have h2 := hd_snd h
  have := ((h2.fun_pow 2).div_const 2).fun_add ((h1.fun_pow 4).div_const 4)
  change HasDerivWithinAt (fun u => (X u).2 ^ 2 / 2 + (X u).1 ^ 4 / 4) _ s t
  convert this using 1
  push_cast
  ring

/-- For `t > 0`, the energy rate `v * v' + θ ^ 3 * θ'` at a state `p = (θ, v)` along the true
field `(θ', v') = (v, -(2 / t) * v - θ ^ 3)` is nonpositive. -/
private lemma En_rate_nonpos {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    p.2 * (-(2 / t) * p.2 - p.1 ^ 3) + p.1 ^ 3 * p.2 ≤ 0 := by
  have e : p.2 * (-(2 / t) * p.2 - p.1 ^ 3) + p.1 ^ 3 * p.2 = -(2 / t) * p.2 ^ 2 := by ring
  rw [e]
  have : 0 ≤ 2 / t * p.2 ^ 2 := by positivity
  linarith

/-!

## D. Global continuation

-/

/-- **Global continuation.** For every `r₀ > 0` and data `(θ₀, v₀)` there are
`θ v : ℝ → ℝ` with `θ r₀ = θ₀` and `v r₀ = v₀` such that `θ' = v` and
`v' = -(2/r) v - θ³` hold with right derivatives for `r ≥ r₀` and two-sided derivatives
for `r > r₀`, and `v r ^ 2 / 2 + θ r ^ 4 / 4 ≤ v₀ ^ 2 / 2 + θ₀ ^ 4 / 4` for `r ≥ r₀`. -/
theorem global_continuation (r₀ θ₀ v₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ θ v : ℝ → ℝ, θ r₀ = θ₀ ∧ v r₀ = v₀ ∧
      (∀ r, r₀ ≤ r → HasDerivWithinAt θ (v r) (Ici r) r ∧
          HasDerivWithinAt v (-(2 / r) * v r - θ r ^ 3) (Ici r) r) ∧
      (∀ r, r₀ < r → HasDerivAt θ (v r) r ∧ HasDerivAt v (-(2 / r) * v r - θ r ^ 3) r) ∧
      (∀ r, r₀ ≤ r → v r ^ 2 / 2 + θ r ^ 4 / 4 ≤ v₀ ^ 2 / 2 + θ₀ ^ 4 / 4) := by
  set x₀ : ℝ × ℝ := (θ₀, v₀) with hx₀
  set E₀ : ℝ := En x₀ with hE₀
  have hE₀0 : 0 ≤ E₀ := En_nonneg _
  set B : ℝ := E₀ + 2 with hBdef
  have hB : 0 ≤ B := by linarith
  set M : ℝ := min (B ^ 2 / 2) (B ^ 4 / 4) with hM
  have hEM : E₀ < M := by
    rw [hM, lt_min_iff]
    have hB2 : 4 ≤ B ^ 2 := by nlinarith
    constructor
    · nlinarith
    · nlinarith
  -- truncated solutions on `[r₀, r₀ + n + 1]`
  let T : ℕ → ℝ := fun n => r₀ + n + 1
  have hT : ∀ n, r₀ ≤ T n := fun n => by simp only [T]; have := n.cast_nonneg (α := ℝ); linarith
  have hex : ∀ n : ℕ, ∃ α : ℝ → ℝ × ℝ, α r₀ = x₀ ∧
      ∀ t ∈ Icc r₀ (T n), HasDerivWithinAt α (G r₀ B t (α t)) (Icc r₀ (T n)) t :=
    fun n => exists_sol hr₀ hB x₀ (T n) (hT n)
  choose α hα0 hα using hex
  have hTmono : ∀ m n : ℕ, m ≤ n → T m ≤ T n := by
    intro m n hmn; simp only [T]; have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  -- uniqueness: pieces agree
  have hagree_le : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc r₀ (T m), α m t = α n t := by
    intro m n hmn
    have hsub : Icc r₀ (T m) ⊆ Icc r₀ (T n) := Icc_subset_Icc_right (hTmono m n hmn)
    apply ODE_solution_unique (v := G r₀ B) (K := K r₀ B hr₀) (fun t => G_lip hr₀ hB t)
    · exact fun t ht => (hα m t ht).continuousWithinAt
    · intro t ht
      exact (hα m t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    · exact fun t ht => ((hα n t (hsub ht)).continuousWithinAt).mono hsub
    · intro t ht
      have ht' : t ∈ Ico r₀ (T n) := ⟨ht.1, lt_of_lt_of_le ht.2 (hTmono m n hmn)⟩
      exact (hα n t (Ico_subset_Icc_self ht')).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht')
    · rw [hα0, hα0]
  have hagree : ∀ m n : ℕ, ∀ t ∈ Icc r₀ (T m), t ∈ Icc r₀ (T n) → α m t = α n t := by
    intro m n t hm hn
    rcases le_total m n with h | h
    · exact hagree_le m n h t hm
    · exact (hagree_le n m h t hn).symm
  -- glued truncated solution
  let N : ℝ → ℕ := fun t => ⌈t - r₀⌉₊
  let X : ℝ → ℝ × ℝ := fun t => α (N t) t
  have hNlt : ∀ t, t < T (N t) := by
    intro t; simp only [T, N]; have := Nat.le_ceil (t - r₀); linarith
  have hXeq : ∀ n : ℕ, ∀ t ∈ Icc r₀ (T n), X t = α n t := by
    intro n t ht
    exact hagree (N t) n t ⟨ht.1, (hNlt t).le⟩ ht
  have hX0 : X r₀ = x₀ := by rw [hXeq 0 r₀ ⟨le_rfl, hT 0⟩, hα0]
  have hXd : ∀ t, r₀ < t → HasDerivAt X (G r₀ B t (X t)) t := by
    intro t ht
    set n := N t
    have hmem : Icc r₀ (T n) ∈ 𝓝 t := Icc_mem_nhds ht (hNlt t)
    have h1 := (hα n t ⟨ht.le, (hNlt t).le⟩).hasDerivAt hmem
    rw [hXeq n t ⟨ht.le, (hNlt t).le⟩]
    exact h1.congr_of_eventuallyEq (eventuallyEq_of_mem hmem (fun s hs => hXeq n s hs))
  have hXdr : ∀ t, r₀ ≤ t → HasDerivWithinAt X (G r₀ B t (X t)) (Ici t) t := by
    intro t ht
    set n := N t
    have hmem : Icc r₀ (T n) ∈ 𝓝[Ici t] t := Icc_mem_nhdsGE_of_mem ⟨ht, hNlt t⟩
    have h1 := (hα n t ⟨ht, (hNlt t).le⟩).mono_of_mem_nhdsWithin hmem
    rw [hXeq n t ⟨ht, (hNlt t).le⟩]
    exact h1.congr_of_eventuallyEq (eventuallyEq_of_mem hmem (fun s hs => hXeq n s hs))
      (hXeq n t ⟨ht, (hNlt t).le⟩)
  have hXcont : ContinuousOn X (Ici r₀) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with h | h
    · subst h; exact (hXdr r₀ le_rfl).continuousWithinAt
    · exact (hXd t h).continuousAt.continuousWithinAt
  have hEcont : ContinuousOn (fun t => En (X t)) (Ici r₀) := by
    unfold En
    have h1 : ContinuousOn (fun t => (X t).1) (Ici r₀) := continuous_fst.comp_continuousOn hXcont
    have h2 : ContinuousOn (fun t => (X t).2) (Ici r₀) := continuous_snd.comp_continuousOn hXcont
    exact ((h2.pow 2).div_const 2).add ((h1.pow 4).div_const 4)
  -- energy derivative along the truncated solution
  have hEd : ∀ t, r₀ ≤ t → HasDerivWithinAt (fun s => En (X s))
      ((X t).2 * (G r₀ B t (X t)).2 + (X t).1 ^ 3 * (G r₀ B t (X t)).1) (Ici t) t :=
    fun t ht => En_hasDerivWithinAt (hXdr t ht)
  -- inside the box the truncated field is the true one
  have hGtrue : ∀ t, r₀ ≤ t → ∀ p : ℝ × ℝ, En p < M →
      G r₀ B t p = (p.2, -(2 / t) * p.2 - p.1 ^ 3) := by
    intro t ht p hp
    obtain ⟨h1, h2⟩ := box_of_En hB hp
    simp only [G, clamp_of_abs_le h1, clamp_of_abs_le h2, max_eq_left ht]
  -- barrier: the energy stays below `M`
  have hbox : ∀ t, r₀ ≤ t → En (X t) < M := by
    intro t ht
    set ε : ℝ := (M - E₀) / (2 * (1 + (t - r₀))) with hε
    have hden : 0 < 2 * (1 + (t - r₀)) := by linarith
    have hε0 : 0 < ε := div_pos (by linarith) hden
    have hεt : ε * (1 + (t - r₀)) = (M - E₀) / 2 := by
      rw [hε]; field_simp
    let Bnd : ℝ → ℝ := fun s => E₀ + ε + ε * (s - r₀)
    have hbar := image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun s => En (X s)) (B := Bnd) (B' := fun _ => ε) (a := r₀) (b := t)
      (hEcont.mono Icc_subset_Ici_self)
      (fun s hs => hEd s hs.1)
      (by simp only [Bnd, hX0, sub_self, mul_zero, add_zero]; linarith)
      (by fun_prop)
      (by
        intro s _
        have := (((hasDerivAt_id s).sub_const r₀).const_mul ε).const_add (E₀ + ε)
        simpa [Bnd] using this.hasDerivWithinAt)
      (by
        intro s hs heq
        have hsle : Bnd s ≤ E₀ + (M - E₀) / 2 := by
          simp only [Bnd]
          have : ε * (s - r₀) ≤ ε * (t - r₀) :=
            mul_le_mul_of_nonneg_left (by linarith [hs.2]) hε0.le
          nlinarith
        have hlt : En (X s) < M := by
          have : En (X s) = Bnd s := heq
          linarith
        rw [hGtrue s hs.1 (X s) hlt]
        simp only
        have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs.1
        linarith [En_rate_nonpos hs0 (X s)])
    have := hbar ⟨ht, le_rfl⟩
    simp only [Bnd] at this
    nlinarith
  -- conclusions
  refine ⟨fun s => (X s).1, fun s => (X s).2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hX0, hx₀]
  · simp only [hX0, hx₀]
  · intro r hr
    have hG := hGtrue r hr (X r) (hbox r hr)
    have h1 := hd_fst (hXdr r hr)
    have h2 := hd_snd (hXdr r hr)
    rw [hG] at h1 h2
    exact ⟨h1, h2⟩
  · intro r hr
    have hG := hGtrue r hr.le (X r) (hbox r hr.le)
    have h1 := hd_fst' (hXd r hr)
    have h2 := hd_snd' (hXd r hr)
    rw [hG] at h1 h2
    exact ⟨h1, h2⟩
  · -- energy is nonincreasing for the true system
    have hanti : AntitoneOn (fun s => En (X s)) (Ici r₀) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici r₀) hEcont
        (f' := fun t => (X t).2 * (G r₀ B t (X t)).2 + (X t).1 ^ 3 * (G r₀ B t (X t)).1)
      · intro t ht
        rw [interior_Ici] at ht
        exact En_hasDerivWithinAt (hXd t ht).hasDerivWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht' : r₀ ≤ t := le_of_lt ht
        rw [hGtrue t ht' (X t) (hbox t ht')]
        simp only
        exact En_rate_nonpos (lt_trans hr₀ ht) (X t)
    intro r hr
    have := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
    simp only [En, hX0, hx₀] at this
    exact this

end LaneEmden3Cont

end
