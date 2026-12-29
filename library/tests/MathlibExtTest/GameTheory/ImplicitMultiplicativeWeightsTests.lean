/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ImplicitMultiplicativeWeights
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Tests for implicit multiplicative weights

* One row action: the column strategies `y k j ∝ exp (-k A j / η)` from the uniform start, with
  the row player's only strategy, form a run, and the averaged bound says that the average of
  `y 1, …, y K` costs at most `η log |N| / K` more than every column.
* Matching pennies from the uniform pair: the constant run satisfies the hypotheses, and its
  limit is a Nash equilibrium with positive entries.
* A game without an equilibrium with positive entries, `[[1, 1], [0, 0]]`: every run converges
  to the first row and to a column strategy with positive entries.
* Two actions per player from uniform starts: the duality gap of the averages is at most
  `2 η log 2 / K`.
* Regret: over every horizon, each player does at least as well as the strategy it started from.
* `A = 0`: every run is constant, every pair is an equilibrium, and the limit of the last-iterate
  theorem is the start, so it depends on the start.
-/

open Convexity Filter Topology MathlibExt.GameTheory.LemkeHowsonWanted
open MathlibExt.GameTheory.ImplicitMultiplicativeWeights

namespace MathlibExtTest.GameTheory.ImplicitMultiplicativeWeights

/-! ### One row action -/

section OneRow

variable {N : Type} [Fintype N] [Nonempty N] (a : N → ℝ) (η : ℝ)

-- The column strategies of the run against the only row strategy.
private noncomputable def colRun (k : ℕ) : StdSimplex ℝ N :=
  StdSimplex.normalize (fun j => Real.exp (-(k * a j) / η)) fun _ => (Real.exp_pos _).le

private theorem colRun_weights (k : ℕ) (j : N) :
    (colRun a η k).weights j =
      Real.exp (-(k * a j) / η) / ∑ j', Real.exp (-(k * a j') / η) := by
  rw [colRun, StdSimplex.normalize_weights, StdSimplex.normalizeWeights_of_pos
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)]

private theorem colRun_pos (k : ℕ) (j : N) : 0 < (colRun a η k).weights j := by
  rw [colRun_weights]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

-- The run satisfies the update equations, and the average of its column strategies costs at
-- most `η log |N| / K` more than every column.
example (hη : 0 < η) (K : ℕ) (hK : 0 < K) (j : N) :
    ∑ j', a j' * ((∑ k ∈ Finset.range K, (colRun a η (k + 1)).weights j') / K) - a j ≤
      η * Real.log (Fintype.card N) / K := by
  have hrun := (implicitMultiplicativeWeights_bounds (A := fun _ j => a j) hη
    (x := fun _ => StdSimplex.single ()) (y := colRun a η) (fun _ => by simp)
    (colRun_pos a η 0) (fun k => ⟨Real.exp (-(∑ j, a j * (colRun a η (k + 1)).weights j) / η),
      fun _ => by simp [← Real.exp_add, neg_div]⟩)
    (fun k => ⟨(∑ j', Real.exp (-(k * a j') / η)) / ∑ j', Real.exp (-((k + 1 : ℕ) * a j') / η),
      fun j => by
        simp only [colRun_weights, StdSimplex.weights_single, Fintype.univ_unit,
          Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
        have h1 : 0 < ∑ j', Real.exp (-(k * a j') / η) :=
          Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
        have h2 : 0 < ∑ j', Real.exp (-((k + 1 : ℕ) * a j') / η) :=
          Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
        have he : Real.exp (-((k + 1 : ℕ) * a j) / η) =
            Real.exp (-(k * a j) / η) * Real.exp (-a j / η) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [he]
        field_simp⟩)).2.2.2.2
  have h := hrun (fun _ => by simp) (fun j' => by
    rw [colRun_weights]
    simp [Finset.card_univ]) K hK () j
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hone : (∑ k ∈ Finset.range K, (StdSimplex.single (R := ℝ) ()).weights ()) / K = 1 := by
    simp [hK']
  simp only [Fintype.univ_unit, Finset.sum_singleton, hone, one_mul, Fintype.card_unit,
    Nat.cast_one, Real.log_one, zero_add] at h
  exact h

end OneRow

/-! ### Matching pennies -/

-- Matching pennies: the row player wins `1` when the actions match and loses `1` otherwise.
private def pennies : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]

private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by simp)

private theorem half_weights (i : Fin 2) : half.weights i = 1 / 2 := by
  simp [half]

private theorem bilinPayoff_half_right (p : StdSimplex ℝ (Fin 2)) :
    bilinPayoff pennies p half = 0 := by
  simp [bilinPayoff, Fin.sum_univ_two, half_weights, pennies]

private theorem bilinPayoff_half_left (q : StdSimplex ℝ (Fin 2)) :
    bilinPayoff pennies half q = 0 := by
  simp [bilinPayoff, Fin.sum_univ_two, half_weights, pennies]
  ring

private theorem half_isNash : IsBimatrixNash pennies (fun i j => -pennies i j) half half := by
  refine ⟨fun p => by rw [bilinPayoff_half_right, bilinPayoff_half_right], fun q => ?_⟩
  simp only [bilinPayoff, neg_mul, mul_neg, Finset.sum_neg_distrib]
  have h1 := bilinPayoff_half_left q
  have h2 := bilinPayoff_half_left half
  simp only [bilinPayoff] at h1 h2
  rw [h1, h2]

-- From the uniform pair the constant run satisfies the update equations, and its limit is a Nash
-- equilibrium with positive entries, because the uniform pair is one.
example {η : ℝ} (hη : 0 < η) :
    ∃ (xs ys : StdSimplex ℝ (Fin 2)), IsBimatrixNash pennies (fun i j => -pennies i j) xs ys ∧
      (∀ i, 0 < xs.weights i) ∧ (∀ j, 0 < ys.weights j) ∧
      Tendsto (fun _ : ℕ => fun i => half.weights i) atTop (𝓝 fun i => xs.weights i) ∧
      Tendsto (fun _ : ℕ => fun j => half.weights j) atTop (𝓝 fun j => ys.weights j) := by
  have hpos : ∀ i, 0 < half.weights i := fun i => by rw [half_weights]; norm_num
  obtain ⟨xs, ys, hNE, hsupp, hxt, hyt⟩ := implicitMultiplicativeWeights_tendsto (A := pennies)
    hη (x := fun _ => half) (y := fun _ => half) hpos hpos
    (fun _ => ⟨1, fun i => by fin_cases i <;> simp [Fin.sum_univ_two, half_weights, pennies]⟩)
    (fun _ => ⟨1, fun j => by fin_cases j <;> simp [Fin.sum_univ_two, half_weights, pennies]⟩)
  exact ⟨xs, ys, hNE, fun i => (hsupp half half half_isNash).1 i (hpos i),
    fun j => (hsupp half half half_isNash).2 j (hpos j), hxt, hyt⟩

/-! ### A game without an equilibrium with positive entries -/

-- The first row dominates: every equilibrium plays it, so no equilibrium has positive entries.
private def dom : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

private theorem sum_two (p : StdSimplex ℝ (Fin 2)) : p.weights 0 + p.weights 1 = 1 := by
  rw [← p.total_of_fintype, Fin.sum_univ_two]

private theorem dom_pay (p q : StdSimplex ℝ (Fin 2)) : bilinPayoff dom p q = p.weights 0 := by
  have := sum_two q
  simp only [bilinPayoff, Fin.sum_univ_two, dom, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination p.weights 0 * this

private noncomputable def first : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![1, 0] (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_two])

private theorem first_weights (i : Fin 2) : first.weights i = ![1, 0] i :=
  StdSimplex.ofWeights_weights _ _ _ i

private theorem dom_isNash (q : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash dom (fun i j => -dom i j) first q := by
  refine ⟨fun p => ?_, fun q' => ?_⟩
  · rw [dom_pay, dom_pay, first_weights, Matrix.cons_val_zero]
    linarith [sum_two p, p.weights_nonneg 1]
  · simp only [bilinPayoff, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
    have h1 := dom_pay first q'
    have h2 := dom_pay first q
    simp only [bilinPayoff] at h1 h2
    rw [h1, h2]

-- Every run converges to the first row and to a column strategy with positive entries.
example {η : ℝ} (hη : 0 < η) (x y : ℕ → StdSimplex ℝ (Fin 2)) (hx0 : ∀ i, 0 < (x 0).weights i)
    (hy0 : ∀ j, 0 < (y 0).weights j)
    (hxu : ∀ k, ∃ c : ℝ, ∀ i, (x (k + 1)).weights i =
      c * (x k).weights i * Real.exp ((∑ j, dom i j * (y (k + 1)).weights j) / η))
    (hyu : ∀ k, ∃ d : ℝ, ∀ j, (y (k + 1)).weights j =
      d * (y k).weights j * Real.exp (-(∑ i, (x (k + 1)).weights i * dom i j) / η)) :
    ∃ ys : StdSimplex ℝ (Fin 2), (∀ j, 0 < ys.weights j) ∧
      Tendsto (fun k i => (x k).weights i) atTop (𝓝 ![1, 0]) ∧
      Tendsto (fun k j => (y k).weights j) atTop (𝓝 fun j => ys.weights j) := by
  obtain ⟨xs, ys, hNE, hsupp, hxt, hyt⟩ :=
    implicitMultiplicativeWeights_tendsto hη hx0 hy0 hxu hyu
  have hpos : ∀ j, 0 < half.weights j := fun j => by rw [half_weights]; norm_num
  refine ⟨ys, fun j => (hsupp first half (dom_isNash half)).2 j (hpos j), ?_, hyt⟩
  have h := hNE.1 first
  rw [dom_pay, dom_pay, first_weights] at h
  have h0 : xs.weights 0 = 1 := by
    simp only [Matrix.cons_val_zero] at h
    linarith [sum_two xs, xs.weights_nonneg 1]
  have hlim : (fun i => xs.weights i) = ![1, 0] := by
    funext i
    fin_cases i
    · simpa using h0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [sum_two xs]
  rwa [hlim] at hxt

/-! ### Two actions per player from uniform starts -/

-- The duality gap of the averages is at most `2 η log 2 / K`.
example (A : Fin 2 → Fin 2 → ℝ) {η : ℝ} (hη : 0 < η) (x y : ℕ → StdSimplex ℝ (Fin 2))
    (hxu : ∀ k, ∃ c : ℝ, ∀ i, (x (k + 1)).weights i =
      c * (x k).weights i * Real.exp ((∑ j, A i j * (y (k + 1)).weights j) / η))
    (hyu : ∀ k, ∃ d : ℝ, ∀ j, (y (k + 1)).weights j =
      d * (y k).weights j * Real.exp (-(∑ i, (x (k + 1)).weights i * A i j) / η))
    (hx0 : ∀ i, (x 0).weights i = 1 / 2) (hy0 : ∀ j, (y 0).weights j = 1 / 2) (K : ℕ)
    (hK : 0 < K) (i j : Fin 2) :
    ∑ j', A i j' * ((∑ k ∈ Finset.range K, (y (k + 1)).weights j') / K) -
        ∑ i', ((∑ k ∈ Finset.range K, (x (k + 1)).weights i') / K) * A i' j ≤
      2 * η * Real.log 2 / K := by
  have h := (implicitMultiplicativeWeights_bounds hη (fun i => by rw [hx0]; norm_num)
    (fun j => by rw [hy0]; norm_num) hxu hyu).2.2.2.2
    (fun i => by rw [hx0]; simp) (fun j => by rw [hy0]; simp) K hK i j
  have e : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  rw [e] at h
  calc _ ≤ _ := h
    _ = 2 * η * Real.log 2 / K := by ring

/-! ### Regret against the start -/

private theorem kl_self {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) (hp : ∀ i, 0 < p.weights i) :
    kl p p = 0 := by
  simp [kl, div_self (hp _).ne']

-- Over every horizon, each player does at least as well as the strategy it started from.
example {M N : Type*} [Fintype M] [Fintype N] (A : M → N → ℝ) {η : ℝ} (hη : 0 < η)
    (x : ℕ → StdSimplex ℝ M) (y : ℕ → StdSimplex ℝ N) (hx0 : ∀ i, 0 < (x 0).weights i)
    (hy0 : ∀ j, 0 < (y 0).weights j)
    (hxu : ∀ k, ∃ c : ℝ, ∀ i, (x (k + 1)).weights i =
      c * (x k).weights i * Real.exp ((∑ j, A i j * (y (k + 1)).weights j) / η))
    (hyu : ∀ k, ∃ d : ℝ, ∀ j, (y (k + 1)).weights j =
      d * (y k).weights j * Real.exp (-(∑ i, (x (k + 1)).weights i * A i j) / η)) (K : ℕ) :
    ∑ k ∈ Finset.range K, (bilinPayoff A (x 0) (y (k + 1)) -
        bilinPayoff A (x (k + 1)) (y (k + 1))) ≤ 0 ∧
      ∑ k ∈ Finset.range K, (bilinPayoff A (x (k + 1)) (y (k + 1)) -
        bilinPayoff A (x (k + 1)) (y 0)) ≤ 0 := by
  obtain ⟨hrx, hry⟩ := (implicitMultiplicativeWeights_bounds hη hx0 hy0 hxu hyu).2.1
  have h1 := hrx (x 0) K
  have h2 := hry (y 0) K
  rw [kl_self _ hx0, mul_zero] at h1
  rw [kl_self _ hy0, mul_zero] at h2
  exact ⟨h1, h2⟩

/-! ### The zero matrix -/

-- With `A = 0` the constant run at any start with positive entries satisfies the hypotheses, the
-- start is an equilibrium, and the limit given by the last-iterate theorem is the start.
example {η : ℝ} (hη : 0 < η) (x₀ y₀ : StdSimplex ℝ (Fin 2)) (hx₀ : ∀ i, 0 < x₀.weights i)
    (hy₀ : ∀ j, 0 < y₀.weights j) :
    ∃ (xs ys : StdSimplex ℝ (Fin 2)),
      IsBimatrixNash (fun _ _ => (0 : ℝ)) (fun _ _ => -(0 : ℝ)) xs ys ∧ xs = x₀ ∧ ys = y₀ := by
  have hNE : IsBimatrixNash (fun _ _ => (0 : ℝ)) (fun _ _ => -(0 : ℝ)) x₀ y₀ :=
    ⟨fun p => by simp [bilinPayoff], fun q => by simp [bilinPayoff]⟩
  obtain ⟨xs, ys, hNE', -, hxt, hyt⟩ := implicitMultiplicativeWeights_tendsto
    (A := fun _ _ => (0 : ℝ)) hη (x := fun _ => x₀) (y := fun _ => y₀) hx₀ hy₀
    (fun _ => ⟨1, fun i => by simp⟩) (fun _ => ⟨1, fun j => by simp⟩)
  have hx := tendsto_nhds_unique hxt tendsto_const_nhds
  have hy := tendsto_nhds_unique hyt tendsto_const_nhds
  exact ⟨xs, ys, hNE', StdSimplex.ext (Finsupp.ext fun i => congrFun hx i),
    StdSimplex.ext (Finsupp.ext fun j => congrFun hy j)⟩

end MathlibExtTest.GameTheory.ImplicitMultiplicativeWeights
