/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.GameTheory.OptimisticHedgeSmoothness
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.StackelbergCommitment
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Last-iterate convergence of optimistic Hedge in constant-sum games

Let `A` be a real matrix with entries in `[0, 1]` whose rows and columns are the actions of two
players, and suppose that the game in which the row player pays `1 - A i j` and the column player
pays `A i j` has a unique Nash equilibrium. If both players run optimistic Hedge with a constant
step size `0 < η ≤ 1/8` from positive mixed strategies, with any initial loss prediction, their
mixed strategies converge to the equilibrium (`IsPairRun.tendsto`, for runs given by their update
equations). In particular the run `MathlibExt.GameTheory.OptimisticHedge.optimisticHedge`, which
starts with uniform play and zero previous loss, converges for every such step size, and
`optimisticHedge_tendsto_of_unique` holds with `η₀ = 1/8`, `T = 0` and `η' = η`.

## Main results

* `optimisticHedge_tendsto_of_unique_of_le`: for every step size `0 < η ≤ 1/8`, the run
  `optimisticHedge` converges to the unique Nash equilibrium.
* `optimisticHedge_tendsto_of_unique`: last-iterate convergence of optimistic Hedge with zero
  previous loss, in the form of the wanted statement.

## Implementation notes

* The equilibria are those of `MathlibExt.GameTheory.LemkeHowsonWanted.IsBimatrixNash` for the
  payoff matrices `A` and `1 - A`; `isBimatrixNash_one_sub_iff` restates them by pure deviations.
* The potential follows Lemma 1 and Eq. (3) of Wei, Lee, Zhang and Luo, with an exact identity in
  place of their inequality. The secondary iterate `zhat η p ℓ t`, proportional to
  `p t * exp (η ℓ t)`, follows plain multiplicative weights (`IsPlayerRun.hat_succ`), and `p t` is
  proportional to `zhat η p ℓ t * exp (-η ℓ t)` (`IsPlayerRun.eq_hat`). The three-point identity
  (`three_point`, `IsPlayerRun.step`) writes the change of the cross entropy from the equilibrium
  to the secondary iterate as minus two Kullback–Leibler divergences, minus `η` times a
  monotonicity gap that is nonnegative at an equilibrium (`gap_nonneg`), and minus a cross term
  bounded by products of `ℓ¹` steps (`abs_sum_sum_le`). Pinsker's inequality turns the
  divergences into squared steps, so for `η ≤ 1/8` the potential `hedgePot` decreases by an
  eighth of the squared steps (`IsPairRun.pot_succ_le`). Hence the steps tend to `0`, and the
  bounded cross entropy keeps the secondary iterates away from `0` on the support of the
  equilibrium (`IsPairRun.potential`, `exp_le_of_cross_le`). Where `hedgePot` adds a quarter of
  a squared `ℓ¹` distance, Wei et al. add a sixteenth of a Kullback–Leibler divergence; their
  runs start with a plain multiplicative-weights step from the uniform strategies.
* In place of the rates of Wei et al. (their Lemma 2 and Theorem 3), the convergence comes from
  compactness and an identification of the limit points, derived here. Along a convergent
  subsequence the secondary iterates have the same limit, and the logarithms of the ratios of
  multiplicative weights make the losses of the actions in the support of the limit equal
  (`IsPlayerRun.limit`). Such a limit is the equilibrium (`eq_of_limit`): mixing a little of it
  into the equilibrium would give a second equilibrium (`eq_of_equalizes`), because a unique
  equilibrium is strictly complementary (`lt_of_unique`). Wei et al. obtain this from their
  Lemma 13, by which every zero-sum matrix game has a strictly complementary equilibrium; here it
  is proved from Farkas' lemma `Matrix.exists_nonneg_mulVec_le_iff`.

## References

* [C. Daskalakis and I. Panageas, *Last-Iterate Convergence: Zero-Sum Games and Constrained
  Min-Max Optimization* (Theorem 1.1, restated as Theorem 2.7)][daskalakis2019last]
* [C.-Y. Wei, C.-W. Lee, M. Zhang and H. Luo, *Linear Last-iterate Convergence in Constrained
  Saddle-point Optimization* (§3, Lemma 1; §4, Eq. (3), Lemma 2 and Theorem 3; App. D.1,
  Definition 2 and Lemma 13)][wei2021linear]
-/

namespace WantedExt.GameTheory.OptimisticHedgeLastIterate

open Filter Topology Convexity
open MathlibExt.GameTheory.OptimisticHedge
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash)
open MathlibExt.InformationTheory.Pinsker (csiszar_kullback_pinsker)

/-! ### Exponential reweighting -/

section ExpWeight

open Finset Real

private theorem log_expWeight {d : ℕ} {p : Fin d → ℝ} (hp : ∀ a, 0 < p a) (g : Fin d → ℝ)
    (a : Fin d) :
    log (expWeight p g a) = log (p a) + g a - log (∑ b, p b * exp (g b)) := by
  have : Nonempty (Fin d) := ⟨a⟩
  have hZ : 0 < ∑ b, p b * exp (g b) :=
    sum_pos (fun b _ => mul_pos (hp b) (exp_pos _)) univ_nonempty
  rw [expWeight, log_div (mul_pos (hp a) (exp_pos _)).ne' hZ.ne',
    log_mul (hp a).ne' (exp_pos _).ne', log_exp]

private theorem le_one_of_sum {d : ℕ} {p : Fin d → ℝ} (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (a : Fin d) : p a ≤ 1 :=
  (single_le_sum (fun b _ => (hp b).le) (mem_univ a)).trans_eq hp1

private theorem cross_nonneg {d : ℕ} {u p : Fin d → ℝ} (hu : ∀ a, 0 ≤ u a)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) : 0 ≤ -∑ a, u a * log (p a) :=
  neg_nonneg.2 (sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hu a)
    (log_nonpos (hp a).le (le_one_of_sum hp hp1 a)))

-- The exact three-point identity behind the potential, for the reweightings of a positive `r`
-- by `g` and by `h`, against any `u` summing to `1`.
private theorem three_point {d : ℕ} {u r : Fin d → ℝ} (hr : ∀ a, 0 < r a) (hu : ∑ a, u a = 1)
    (g h : Fin d → ℝ) (hq : ∑ a, expWeight r g a = 1) (hp : ∑ a, expWeight r h a = 1) :
    -∑ a, u a * log (expWeight r g a) =
      -∑ a, u a * log (r a) -
        ∑ a, expWeight r g a * log (expWeight r g a / expWeight r h a) -
        ∑ a, expWeight r h a * log (expWeight r h a / r a) +
        ∑ a, (expWeight r h a - u a) * g a +
        ∑ a, (expWeight r g a - expWeight r h a) * (g a - h a) := by
  set q := expWeight r g
  set p := expWeight r h
  set Lg := log (∑ b, r b * exp (g b))
  set Lh := log (∑ b, r b * exp (h b))
  have key : ∀ a, -(u a * log (q a)) - (-(u a * log (r a)) - q a * log (q a / p a) -
      p a * log (p a / r a) + (p a - u a) * g a + (q a - p a) * (g a - h a)) =
      (u a - q a) * Lg + (q a - p a) * Lh := by
    intro a
    have hqa := expWeight_pos hr g a
    have hpa := expWeight_pos hr h a
    rw [log_div hqa.ne' hpa.ne', log_div hpa.ne' (hr a).ne', log_expWeight hr g a,
      log_expWeight hr h a]
    ring
  have hsum : ∑ a, (-(u a * log (q a)) - (-(u a * log (r a)) - q a * log (q a / p a) -
      p a * log (p a / r a) + (p a - u a) * g a + (q a - p a) * (g a - h a))) = 0 := by
    rw [sum_congr rfl fun a _ => key a, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
      sum_sub_distrib, hu, hq, hp]
    ring
  simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib] at hsum
  linarith

end ExpWeight

/-! ### Equilibria of the constant-sum game -/

section Equilibrium

open Finset
open MathlibExt.GameTheory.LemkeHowsonWanted (bilinPayoff bilinPayoff_eq_left
  isBimatrixNash_iff_forall_pure_deviation_le)

variable {m k : ℕ}

-- The expected payoff of the matrix `1 - A` is one minus that of `A`.
private theorem bilinPayoff_one_sub (A : Fin m → Fin k → ℝ) (x : StdSimplex ℝ (Fin m))
    (y : StdSimplex ℝ (Fin k)) :
    bilinPayoff (fun i j => 1 - A i j) x y = 1 - bilinPayoff A x y := by
  simp only [bilinPayoff, mul_sub, sub_mul, mul_one, sum_sub_distrib, ← mul_sum,
    StdSimplex.total_of_fintype]

-- The Nash equilibria of the game in which the row player earns `A` and the column player earns
-- `1 - A` are the pairs at which no pure deviation helps either player.
private theorem isBimatrixNash_one_sub_iff (A : Fin m → Fin k → ℝ) (x : StdSimplex ℝ (Fin m))
    (y : StdSimplex ℝ (Fin k)) :
    IsBimatrixNash A (fun i j => 1 - A i j) x y ↔
      (∀ a, ∑ b, A a b * y.weights b ≤ bilinPayoff A x y) ∧
        ∀ b, bilinPayoff A x y ≤ ∑ a, x.weights a * A a b := by
  have h1 : ∀ i, bilinPayoff A (StdSimplex.single i) y = ∑ b, A i b * y.weights b := fun i => by
    simp [bilinPayoff, Finsupp.single_apply]
  have h2 : ∀ j, bilinPayoff (fun i j => 1 - A i j) x (StdSimplex.single j) =
      1 - ∑ a, x.weights a * A a j := fun j => by
    simp [MathlibExt.GameTheory.bilinPayoff_single_right, mul_sub, sum_sub_distrib]
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  simp only [h1, h2, bilinPayoff_one_sub, sub_le_sub_iff_left]

-- Measured from an equilibrium, the monotonicity gap of the costs `1 - A y` and `Aᵀ x` at a pair
-- of mixed strategies is nonnegative.
private theorem gap_nonneg {A : Fin m → Fin k → ℝ} {xs : StdSimplex ℝ (Fin m)}
    {ys : StdSimplex ℝ (Fin k)} (hNE : IsBimatrixNash A (fun i j => 1 - A i j) xs ys)
    {x : Fin m → ℝ} {y : Fin k → ℝ} (hx : ∀ a, 0 ≤ x a) (hx1 : ∑ a, x a = 1)
    (hy : ∀ b, 0 ≤ y b) (hy1 : ∑ b, y b = 1) :
    0 ≤ ∑ a, (x a - xs.weights a) * ∑ b, y b * (1 - A a b) +
      ∑ b, (y b - ys.weights b) * ∑ a, x a * A a b := by
  have h1 := hNE.1 (StdSimplex.ofWeights x hx hx1)
  have h2 := hNE.2 (StdSimplex.ofWeights y hy hy1)
  rw [bilinPayoff_one_sub, bilinPayoff_one_sub, sub_le_sub_iff_left] at h2
  rw [bilinPayoff_eq_left, bilinPayoff_eq_left] at h1 h2
  simp only [StdSimplex.ofWeights_weights] at h1 h2
  have e1 : ∑ a, (x a - xs.weights a) * ∑ b, y b * (1 - A a b) =
      ∑ a, xs.weights a * ∑ b, A a b * y b - ∑ a, x a * ∑ b, A a b * y b := by
    have : ∀ a, (x a - xs.weights a) * ∑ b, y b * (1 - A a b) =
        (x a - xs.weights a) - (x a * ∑ b, A a b * y b - xs.weights a * ∑ b, A a b * y b) := by
      intro a
      have : ∑ b, y b * (1 - A a b) = 1 - ∑ b, A a b * y b := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hy1]
        congr 1
        exact sum_congr rfl fun b _ => mul_comm _ _
      rw [this]
      ring
    rw [sum_congr rfl fun a _ => this a, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, hx1,
      xs.total_of_fintype]
    ring
  have e2 : ∑ b, (y b - ys.weights b) * ∑ a, x a * A a b =
      ∑ a, x a * ∑ b, A a b * y b - ∑ a, x a * ∑ b, A a b * ys.weights b := by
    simp only [mul_sum, ← sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e1, e2]
  linarith

-- The bilinear bound behind the Lipschitz estimate of the costs.
private theorem abs_sum_sum_le (u : Fin m → ℝ) (v : Fin k → ℝ)
    (C : Fin m → Fin k → ℝ) (hC : ∀ a b, |C a b| ≤ 1) :
    |∑ a, u a * ∑ b, v b * C a b| ≤ (∑ a, |u a|) * ∑ b, |v b| := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun b _ => ?_)) (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hC a b)

private theorem sum_abs_sub_le {d : ℕ} (p q r : Fin d → ℝ) :
    ∑ a, |p a - r a| ≤ ∑ a, |p a - q a| + ∑ a, |q a - r a| := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun a _ => abs_sub_le _ _ _

end Equilibrium

/-! ### Runs of optimistic Hedge -/

section Run

open Finset Real

-- One player's optimistic Hedge iterates `p t` with step size `η` on the losses `ℓ t`, from a
-- positive mixed strategy.
private structure IsPlayerRun {d : ℕ} (η : ℝ) (p ℓ : ℕ → Fin d → ℝ) : Prop where
  pos : ∀ a, 0 < p 0 a
  sum : ∑ a, p 0 a = 1
  succ : ∀ t, p (t + 1) = expWeight (p t) fun a => -η * (2 * ℓ (t + 1) a - ℓ t a)

-- The secondary sequence `p̂ t ∝ p t · exp (η ℓ t)` of optimistic Hedge, which follows plain
-- multiplicative weights on the same losses.
private noncomputable def zhat {d : ℕ} (η : ℝ) (p ℓ : ℕ → Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  expWeight (p t) fun a => η * ℓ t a

private theorem IsPlayerRun.pos_all {d : ℕ} {η : ℝ} {p ℓ : ℕ → Fin d → ℝ}
    (h : IsPlayerRun η p ℓ) (t : ℕ) (a : Fin d) : 0 < p t a := by
  induction t generalizing a with
  | zero => exact h.pos a
  | succ t ih => rw [h.succ t]; exact expWeight_pos ih _ a

private theorem IsPlayerRun.sum_all {d : ℕ} [NeZero d] {η : ℝ} {p ℓ : ℕ → Fin d → ℝ}
    (h : IsPlayerRun η p ℓ) (t : ℕ) : ∑ a, p t a = 1 := by
  cases t with
  | zero => exact h.sum
  | succ t => rw [h.succ t]; exact sum_expWeight (h.pos_all t) _

private theorem IsPlayerRun.hat_pos {d : ℕ} {η : ℝ} {p ℓ : ℕ → Fin d → ℝ}
    (h : IsPlayerRun η p ℓ) (t : ℕ) (a : Fin d) : 0 < zhat η p ℓ t a :=
  expWeight_pos (h.pos_all t) _ a

private theorem IsPlayerRun.hat_sum {d : ℕ} [NeZero d] {η : ℝ} {p ℓ : ℕ → Fin d → ℝ}
    (h : IsPlayerRun η p ℓ) (t : ℕ) : ∑ a, zhat η p ℓ t a = 1 :=
  sum_expWeight (h.pos_all t) _

private theorem IsPlayerRun.hat_succ {d : ℕ} {η : ℝ} {p ℓ : ℕ → Fin d → ℝ}
    (h : IsPlayerRun η p ℓ) (t : ℕ) :
    zhat η p ℓ (t + 1) = expWeight (zhat η p ℓ t) fun a => -η * ℓ (t + 1) a := by
  rw [zhat, zhat, h.succ t, expWeight_expWeight (h.pos_all t), expWeight_expWeight (h.pos_all t)]
  congr 1
  funext a
  ring

private theorem IsPlayerRun.eq_hat {d : ℕ} [NeZero d] {η : ℝ} {p ℓ : ℕ → Fin d → ℝ}
    (h : IsPlayerRun η p ℓ) (t : ℕ) :
    p t = expWeight (zhat η p ℓ t) fun a => -η * ℓ t a := by
  rw [zhat, expWeight_expWeight (h.pos_all t)]
  exact (expWeight_const (h.sum_all t) (c := 0) fun a => by ring).symm

-- The exact one-step identity for the cross entropy `-∑ u log p̂` against any `u` summing to
-- `1`.
private theorem IsPlayerRun.step {d : ℕ} [NeZero d] {η : ℝ} {p ℓ : ℕ → Fin d → ℝ}
    (h : IsPlayerRun η p ℓ) {u : Fin d → ℝ} (hu : ∑ a, u a = 1) (t : ℕ) :
    -∑ a, u a * log (zhat η p ℓ (t + 1) a) =
      -∑ a, u a * log (zhat η p ℓ t a) -
        ∑ a, zhat η p ℓ (t + 1) a * log (zhat η p ℓ (t + 1) a / p t a) -
        ∑ a, p t a * log (p t a / zhat η p ℓ t a) -
        η * ∑ a, (p t a - u a) * ℓ (t + 1) a -
        η * ∑ a, (zhat η p ℓ (t + 1) a - p t a) * (ℓ (t + 1) a - ℓ t a) := by
  have key := three_point (h.hat_pos t) hu (fun a => -η * ℓ (t + 1) a) (fun a => -η * ℓ t a)
    (by rw [← h.hat_succ t]; exact h.hat_sum (t + 1)) (by rw [← h.eq_hat t]; exact h.sum_all t)
  rw [← h.hat_succ t, ← h.eq_hat t] at key
  have e1 : ∑ a, (p t a - u a) * (-η * ℓ (t + 1) a) = -(η * ∑ a, (p t a - u a) * ℓ (t + 1) a) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, (zhat η p ℓ (t + 1) a - p t a) * (-η * ℓ (t + 1) a - -η * ℓ t a) =
      -(η * ∑ a, (zhat η p ℓ (t + 1) a - p t a) * (ℓ (t + 1) a - ℓ t a)) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by ring
  linarith

-- Both players run optimistic Hedge with step size `η` in the game in which the row player
-- pays `1 - A` and the column player pays `A`.
private structure IsPairRun {m k : ℕ} (A : Fin m → Fin k → ℝ) (η : ℝ) (x : ℕ → Fin m → ℝ)
    (y : ℕ → Fin k → ℝ) (lx : ℕ → Fin m → ℝ) (ly : ℕ → Fin k → ℝ) : Prop where
  row : IsPlayerRun η x lx
  col : IsPlayerRun η y ly
  row_loss : ∀ t a, lx (t + 1) a = ∑ b, y t b * (1 - A a b)
  col_loss : ∀ t b, ly (t + 1) b = ∑ a, x t a * A a b

-- The potential: the cross entropies from the equilibrium to the secondary iterates plus a
-- quarter of the squared `ℓ¹` distances between the secondary and the primary iterates.
private noncomputable def hedgePot {m k : ℕ} (η : ℝ) (xs : StdSimplex ℝ (Fin m))
    (ys : StdSimplex ℝ (Fin k)) (x : ℕ → Fin m → ℝ) (y : ℕ → Fin k → ℝ) (lx : ℕ → Fin m → ℝ)
    (ly : ℕ → Fin k → ℝ) (t : ℕ) : ℝ :=
  -∑ a, xs.weights a * log (zhat η x lx (t + 1) a) -
      ∑ b, ys.weights b * log (zhat η y ly (t + 1) b) +
    ((∑ a, |zhat η x lx (t + 1) a - x t a|) ^ 2 + (∑ b, |zhat η y ly (t + 1) b - y t b|) ^ 2) / 4

-- The real arithmetic of the potential step.
private theorem pot_arith {Px Py Px' Py' K1x K2x K1y K2y g Sx Sy D1x D2x D1y D2y Cx Cy η : ℝ}
    (ix : Px' = Px - K1x - K2x - η * Sx - g - η * Sy + (Py - K1y - K2y - Py'))
    (k1x : D1x ^ 2 ≤ 2 * K1x) (k2x : D2x ^ 2 ≤ 2 * K2x) (k1y : D1y ^ 2 ≤ 2 * K1y)
    (k2y : D2y ^ 2 ≤ 2 * K2y) (hg : 0 ≤ g) (bSx : |Sx| ≤ D1x * (D2y + Cy))
    (bSy : |Sy| ≤ D1y * (D2x + Cx)) (hD1x : 0 ≤ D1x) (hD1y : 0 ≤ D1y) (hD2x : 0 ≤ D2x)
    (hD2y : 0 ≤ D2y) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy) (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8) :
    Px' + Py' + (D1x ^ 2 + D1y ^ 2) / 4 + (D1x ^ 2 + D2x ^ 2 + D1y ^ 2 + D2y ^ 2) / 8 ≤
      Px + Py + (Cx ^ 2 + Cy ^ 2) / 4 := by
  have hSx : -(η * Sx) ≤ (D1x * D2y + D1x * Cy) / 8 := by
    have h2 : 0 ≤ D1x * (D2y + Cy) := mul_nonneg hD1x (add_nonneg hD2y hCy)
    calc -(η * Sx) = η * -Sx := by ring
      _ ≤ η * (D1x * (D2y + Cy)) := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans bSx) hη
      _ ≤ 1 / 8 * (D1x * (D2y + Cy)) := mul_le_mul_of_nonneg_right hη8 h2
      _ = (D1x * D2y + D1x * Cy) / 8 := by ring
  have hSy : -(η * Sy) ≤ (D1y * D2x + D1y * Cx) / 8 := by
    have h2 : 0 ≤ D1y * (D2x + Cx) := mul_nonneg hD1y (add_nonneg hD2x hCx)
    calc -(η * Sy) = η * -Sy := by ring
      _ ≤ η * (D1y * (D2x + Cx)) := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans bSy) hη
      _ ≤ 1 / 8 * (D1y * (D2x + Cx)) := mul_le_mul_of_nonneg_right hη8 h2
      _ = (D1y * D2x + D1y * Cx) / 8 := by ring
  have a1 := two_mul_le_add_sq D1x D2y
  have a2 := two_mul_le_add_sq D1x Cy
  have a3 := two_mul_le_add_sq D1y D2x
  have a4 := two_mul_le_add_sq D1y Cx
  linarith [sq_nonneg D2x, sq_nonneg D2y, sq_nonneg Cx, sq_nonneg Cy]

-- **The potential decreases** for `η ≤ 1/8`, by a multiple of the squared steps.
private theorem IsPairRun.pot_succ_le {m k : ℕ} [NeZero m] [NeZero k] {A : Fin m → Fin k → ℝ}
    (hA : ∀ a b, 0 ≤ A a b ∧ A a b ≤ 1) {η : ℝ} (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8)
    {x : ℕ → Fin m → ℝ} {y : ℕ → Fin k → ℝ} {lx : ℕ → Fin m → ℝ} {ly : ℕ → Fin k → ℝ}
    (h : IsPairRun A η x y lx ly) {xs : StdSimplex ℝ (Fin m)} {ys : StdSimplex ℝ (Fin k)}
    (hNE : IsBimatrixNash A (fun i j => 1 - A i j) xs ys) (t : ℕ) :
    hedgePot η xs ys x y lx ly (t + 1) +
        ((∑ a, |zhat η x lx (t + 1 + 1) a - x (t + 1) a|) ^ 2 +
          (∑ a, |x (t + 1) a - zhat η x lx (t + 1) a|) ^ 2 +
          (∑ b, |zhat η y ly (t + 1 + 1) b - y (t + 1) b|) ^ 2 +
          (∑ b, |y (t + 1) b - zhat η y ly (t + 1) b|) ^ 2) / 8 ≤
      hedgePot η xs ys x y lx ly t := by
  have hx := h.row
  have hy := h.col
  have ix := hx.step xs.total_of_fintype (t + 1)
  have iy := hy.step ys.total_of_fintype (t + 1)
  have egx : ∑ a, (x (t + 1) a - xs.weights a) * lx (t + 1 + 1) a =
      ∑ a, (x (t + 1) a - xs.weights a) * ∑ b, y (t + 1) b * (1 - A a b) :=
    sum_congr rfl fun a _ => by rw [h.row_loss]
  have egy : ∑ b, (y (t + 1) b - ys.weights b) * ly (t + 1 + 1) b =
      ∑ b, (y (t + 1) b - ys.weights b) * ∑ a, x (t + 1) a * A a b :=
    sum_congr rfl fun b _ => by rw [h.col_loss]
  have ecx : ∑ a, (zhat η x lx (t + 1 + 1) a - x (t + 1) a) * (lx (t + 1 + 1) a - lx (t + 1) a) =
      ∑ a, (zhat η x lx (t + 1 + 1) a - x (t + 1) a) *
        ∑ b, (y (t + 1) b - y t b) * (1 - A a b) := by
    refine sum_congr rfl fun a _ => ?_
    rw [h.row_loss (t + 1), h.row_loss t, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun b _ => by ring
  have ecy : ∑ b, (zhat η y ly (t + 1 + 1) b - y (t + 1) b) * (ly (t + 1 + 1) b - ly (t + 1) b) =
      ∑ b, (zhat η y ly (t + 1 + 1) b - y (t + 1) b) * ∑ a, (x (t + 1) a - x t a) * A a b := by
    refine sum_congr rfl fun b _ => ?_
    rw [h.col_loss (t + 1), h.col_loss t, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun a _ => by ring
  rw [egx, ecx] at ix
  rw [egy, ecy] at iy
  have hgap := gap_nonneg hNE (fun a => (hx.pos_all (t + 1) a).le) (hx.sum_all (t + 1))
    (fun b => (hy.pos_all (t + 1) b).le) (hy.sum_all (t + 1))
  have bcx := abs_sum_sum_le (fun a => zhat η x lx (t + 1 + 1) a - x (t + 1) a)
    (fun b => y (t + 1) b - y t b) (fun a b => 1 - A a b) fun a b => by
      rw [abs_le]; constructor <;> linarith [hA a b]
  have bcy := abs_sum_sum_le (fun b => zhat η y ly (t + 1 + 1) b - y (t + 1) b)
    (fun a => x (t + 1) a - x t a) (fun b a => A a b) fun b a => by
      rw [abs_le]; constructor <;> linarith [hA a b]
  have ty := sum_abs_sub_le (y (t + 1)) (zhat η y ly (t + 1)) (y t)
  have tx := sum_abs_sub_le (x (t + 1)) (zhat η x lx (t + 1)) (x t)
  rw [hedgePot, hedgePot]
  refine pot_arith (Sx := ∑ a, (zhat η x lx (t + 1 + 1) a - x (t + 1) a) *
      ∑ b, (y (t + 1) b - y t b) * (1 - A a b))
    (Sy := ∑ b, (zhat η y ly (t + 1 + 1) b - y (t + 1) b) * ∑ a, (x (t + 1) a - x t a) * A a b)
    (g := η * (∑ a, (x (t + 1) a - xs.weights a) * ∑ b, y (t + 1) b * (1 - A a b) +
      ∑ b, (y (t + 1) b - ys.weights b) * ∑ a, x (t + 1) a * A a b)) ?_
    (csiszar_kullback_pinsker _ _ (hx.hat_pos _) (hx.pos_all _) (hx.hat_sum _) (hx.sum_all _))
    (csiszar_kullback_pinsker _ _ (hx.pos_all _) (hx.hat_pos _) (hx.sum_all _) (hx.hat_sum _))
    (csiszar_kullback_pinsker _ _ (hy.hat_pos _) (hy.pos_all _) (hy.hat_sum _) (hy.sum_all _))
    (csiszar_kullback_pinsker _ _ (hy.pos_all _) (hy.hat_pos _) (hy.sum_all _) (hy.hat_sum _))
    (mul_nonneg hη hgap) (bcx.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ =>
      abs_nonneg _))) (bcy.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ =>
      abs_nonneg _))) (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _) hη hη8
  · rw [ix, iy]
    ring
  · exact ty.trans_eq (by rw [add_comm])
  · exact tx.trans_eq (by rw [add_comm])

end Run

/-! ### Consequences of the potential -/

section Potential

open Finset Real

private theorem tendsto_zero_of_sq {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (h : Tendsto (fun t => f t ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have := h.sqrt
  rw [Real.sqrt_zero] at this
  exact this.congr fun t => Real.sqrt_sq (hf t)

-- The potential is nonincreasing, its steps tend to zero, and it bounds the cross entropies.
private theorem IsPairRun.potential {m k : ℕ} [NeZero m] [NeZero k] {A : Fin m → Fin k → ℝ}
    (hA : ∀ a b, 0 ≤ A a b ∧ A a b ≤ 1) {η : ℝ} (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8)
    {x : ℕ → Fin m → ℝ} {y : ℕ → Fin k → ℝ} {lx : ℕ → Fin m → ℝ} {ly : ℕ → Fin k → ℝ}
    (h : IsPairRun A η x y lx ly) {xs : StdSimplex ℝ (Fin m)} {ys : StdSimplex ℝ (Fin k)}
    (hNE : IsBimatrixNash A (fun i j => 1 - A i j) xs ys) :
    Tendsto (fun t => ∑ a, |zhat η x lx (t + 1) a - x t a|) atTop (𝓝 0) ∧
      Tendsto (fun t => ∑ a, |x t a - zhat η x lx t a|) atTop (𝓝 0) ∧
      Tendsto (fun t => ∑ b, |zhat η y ly (t + 1) b - y t b|) atTop (𝓝 0) ∧
      Tendsto (fun t => ∑ b, |y t b - zhat η y ly t b|) atTop (𝓝 0) ∧
      ∀ t, -∑ a, xs.weights a * log (zhat η x lx (t + 1) a) -
          ∑ b, ys.weights b * log (zhat η y ly (t + 1) b) ≤ hedgePot η xs ys x y lx ly 0 := by
  set P := hedgePot η xs ys x y lx ly
  set D : ℕ → ℝ := fun t =>
    ((∑ a, |zhat η x lx (t + 1 + 1) a - x (t + 1) a|) ^ 2 +
      (∑ a, |x (t + 1) a - zhat η x lx (t + 1) a|) ^ 2 +
      (∑ b, |zhat η y ly (t + 1 + 1) b - y (t + 1) b|) ^ 2 +
      (∑ b, |y (t + 1) b - zhat η y ly (t + 1) b|) ^ 2) / 8 with hD
  have hstep : ∀ t, P (t + 1) + D t ≤ P t := fun t => h.pot_succ_le hA hη hη8 hNE t
  have hD0 : ∀ t, 0 ≤ D t := fun t => by positivity
  have hP0 : ∀ t, 0 ≤ P t := fun t => by
    have h1 := cross_nonneg (fun a => xs.weights_nonneg a) (h.row.hat_pos (t + 1))
      (h.row.hat_sum _)
    have h2 := cross_nonneg (fun b => ys.weights_nonneg b) (h.col.hat_pos (t + 1))
      (h.col.hat_sum _)
    have h3 : 0 ≤ ((∑ a, |zhat η x lx (t + 1) a - x t a|) ^ 2 +
        (∑ b, |zhat η y ly (t + 1) b - y t b|) ^ 2) / 4 := by positivity
    simp only [P, hedgePot]
    linarith
  have hanti : Antitone P := antitone_nat_of_succ_le fun t => by linarith [hstep t, hD0 t]
  have hsum : ∀ N, ∑ t ∈ range N, D t ≤ P 0 := by
    have : ∀ N, ∑ t ∈ range N, D t ≤ P 0 - P N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ]; linarith [hstep N]
    exact fun N => (this N).trans (by linarith [hP0 N])
  have hDt : Tendsto D atTop (𝓝 0) := (summable_of_sum_range_le hD0 hsum).tendsto_atTop_zero
  have sq_tendsto : ∀ f : ℕ → ℝ, (∀ t, 0 ≤ f t) → (∀ t, f (t + 1) ^ 2 ≤ 8 * D t) →
      Tendsto f atTop (𝓝 0) := by
    intro f hf hfD
    refine tendsto_zero_of_sq hf ((tendsto_add_atTop_iff_nat 1).1 ?_)
    have h8 : Tendsto (fun t => 8 * D t) atTop (𝓝 0) := by simpa using hDt.const_mul 8
    exact squeeze_zero (fun t => sq_nonneg _) hfD h8
  have hn : ∀ {d : ℕ} (p q : ℕ → Fin d → ℝ) t, 0 ≤ ∑ a, |p t a - q t a| := fun _ _ _ =>
    sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨sq_tendsto _ (fun t => hn (fun t => zhat η x lx (t + 1)) x t) fun t => ?_,
    sq_tendsto _ (fun t => hn x (zhat η x lx) t) fun t => ?_,
    sq_tendsto _ (fun t => hn (fun t => zhat η y ly (t + 1)) y t) fun t => ?_,
    sq_tendsto _ (fun t => hn y (zhat η y ly) t) fun t => ?_, fun t => ?_⟩
  · simp only [hD]
    linarith [sq_nonneg (∑ a, |x (t + 1) a - zhat η x lx (t + 1) a|),
      sq_nonneg (∑ b, |zhat η y ly (t + 1 + 1) b - y (t + 1) b|),
      sq_nonneg (∑ b, |y (t + 1) b - zhat η y ly (t + 1) b|)]
  · simp only [hD]
    linarith [sq_nonneg (∑ a, |zhat η x lx (t + 1 + 1) a - x (t + 1) a|),
      sq_nonneg (∑ b, |zhat η y ly (t + 1 + 1) b - y (t + 1) b|),
      sq_nonneg (∑ b, |y (t + 1) b - zhat η y ly (t + 1) b|)]
  · simp only [hD]
    linarith [sq_nonneg (∑ a, |x (t + 1) a - zhat η x lx (t + 1) a|),
      sq_nonneg (∑ a, |zhat η x lx (t + 1 + 1) a - x (t + 1) a|),
      sq_nonneg (∑ b, |y (t + 1) b - zhat η y ly (t + 1) b|)]
  · simp only [hD]
    linarith [sq_nonneg (∑ a, |x (t + 1) a - zhat η x lx (t + 1) a|),
      sq_nonneg (∑ b, |zhat η y ly (t + 1 + 1) b - y (t + 1) b|),
      sq_nonneg (∑ a, |zhat η x lx (t + 1 + 1) a - x (t + 1) a|)]
  · have h2 : 0 ≤ ((∑ a, |zhat η x lx (t + 1) a - x t a|) ^ 2 +
        (∑ b, |zhat η y ly (t + 1) b - y t b|) ^ 2) / 4 := by positivity
    have h3 : -∑ a, xs.weights a * log (zhat η x lx (t + 1) a) -
        ∑ b, ys.weights b * log (zhat η y ly (t + 1) b) ≤ P t := by
      simp only [P, hedgePot]
      linarith
    exact h3.trans (hanti (Nat.zero_le t))

-- A cross entropy bounded by `B` keeps every coordinate in the support of `u` above
-- `exp (-B / u a)`.
private theorem exp_le_of_cross_le {d : ℕ} {u p : Fin d → ℝ} (hu : ∀ a, 0 ≤ u a)
    (hp : ∀ a, 0 < p a) (hp1 : ∀ a, p a ≤ 1) {B : ℝ}
    (hB : -∑ a, u a * log (p a) ≤ B) {a : Fin d} (ha : 0 < u a) : exp (-B / u a) ≤ p a := by
  rw [← Real.le_log_iff_exp_le (hp a), div_le_iff₀ ha]
  have hterm : ∀ b, 0 ≤ -(u b * log (p b)) := fun b =>
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hu b) (log_nonpos (hp b).le (hp1 b)))
  have := single_le_sum (fun b _ => hterm b) (mem_univ a)
  rw [sum_neg_distrib] at this
  linarith

end Potential

/-! ### A unique equilibrium is strictly complementary -/

section Unique

open Finset
open MathlibExt.GameTheory.LemkeHowsonWanted (bilinPayoff bilinPayoff_eq_left bilinPayoff_eq_right)

variable {m k : ℕ}

-- Transposing the matrix and swapping the two strategies keeps the expected payoff.
private theorem bilinPayoff_transpose (A : Fin m → Fin k → ℝ) (x : StdSimplex ℝ (Fin m))
    (y : StdSimplex ℝ (Fin k)) : bilinPayoff (fun b a => A a b) y x = bilinPayoff A x y := by
  rw [bilinPayoff_eq_left, bilinPayoff_eq_right]
  exact sum_congr rfl fun b _ => congrArg _ (sum_congr rfl fun a _ => mul_comm _ _)

-- Swapping the players turns the game `(A, 1 - A)` into the game `(1 - Aᵀ, Aᵀ)`, of the same
-- form.
private theorem isBimatrixNash_swap_iff {A : Fin m → Fin k → ℝ} {x : StdSimplex ℝ (Fin m)}
    {y : StdSimplex ℝ (Fin k)} :
    IsBimatrixNash (fun b a => 1 - A a b) (fun b a => 1 - (1 - A a b)) y x ↔
      IsBimatrixNash A (fun i j => 1 - A i j) x y := by
  rw [isBimatrixNash_one_sub_iff, isBimatrixNash_one_sub_iff, bilinPayoff_one_sub,
    bilinPayoff_transpose]
  have e1 : ∀ b, ∑ a, (1 - A a b) * x.weights a = 1 - ∑ a, x.weights a * A a b := fun b => by
    simp only [sub_mul, one_mul, sum_sub_distrib, StdSimplex.total_of_fintype]
    exact congrArg _ (sum_congr rfl fun a _ => mul_comm _ _)
  have e2 : ∀ a, ∑ b, y.weights b * (1 - A a b) = 1 - ∑ b, A a b * y.weights b := fun a => by
    simp only [mul_sub, mul_one, sum_sub_distrib, StdSimplex.total_of_fintype]
    exact congrArg _ (sum_congr rfl fun b _ => mul_comm _ _)
  simp only [e1, e2, sub_le_sub_iff_left]
  exact and_comm

-- On the support of the row strategy of an equilibrium, the pure replies to the column strategy
-- earn the value.
private theorem row_eq_of_pos {A : Fin m → Fin k → ℝ} {xs : StdSimplex ℝ (Fin m)}
    {ys : StdSimplex ℝ (Fin k)} (hNE : IsBimatrixNash A (fun i j => 1 - A i j) xs ys)
    {a : Fin m} (ha : 0 < xs.weights a) :
    ∑ b, A a b * ys.weights b = bilinPayoff A xs ys := by
  have hrow := ((isBimatrixNash_one_sub_iff A xs ys).1 hNE).1
  have hz : ∑ i, xs.weights i * (bilinPayoff A xs ys - ∑ b, A i b * ys.weights b) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, StdSimplex.total_of_fintype, one_mul,
      ← bilinPayoff_eq_left, sub_self]
  have := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (xs.weights_nonneg i) (sub_nonneg.2 (hrow i))).1 hz a (mem_univ a)
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 ha.ne'
  · linarith

-- **Strict complementarity.** At the unique equilibrium, every row outside the support of the
-- row strategy is a strictly worse reply to the column strategy than the value.
private theorem lt_of_unique {A : Fin m → Fin k → ℝ} {xs : StdSimplex ℝ (Fin m)}
    {ys : StdSimplex ℝ (Fin k)} (hNE : IsBimatrixNash A (fun i j => 1 - A i j) xs ys)
    (huniq : ∀ x y, IsBimatrixNash A (fun i j => 1 - A i j) x y → x = xs ∧ y = ys)
    {a : Fin m} (ha : xs.weights a = 0) :
    ∑ b, A a b * ys.weights b < bilinPayoff A xs ys := by
  obtain ⟨hrow, hcolv⟩ := (isBimatrixNash_one_sub_iff A xs ys).1 hNE
  set v := bilinPayoff A xs ys
  by_contra hcon
  push Not at hcon
  let M : Matrix (Fin (k + 1)) (Fin m) ℝ := Matrix.of fun r i =>
    Fin.lastCases (if i = a then -1 else 0) (fun b => v - A i b) r
  let c : Fin (k + 1) → ℝ := Fin.lastCases (-1) fun _ => 0
  have hM_cast : ∀ (b : Fin k) (x : Fin m → ℝ),
      (M.mulVec x) b.castSucc = v * ∑ i, x i - ∑ i, x i * A i b := by
    intro b x
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.lastCases_castSucc, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hM_last : ∀ x : Fin m → ℝ, (M.mulVec x) (Fin.last k) = -x a := by
    intro x
    simp [M, Matrix.mulVec, dotProduct]
  have hMt : ∀ (w : Fin (k + 1) → ℝ) (i : Fin m), (M.transpose.mulVec w) i =
      v * ∑ b : Fin k, w b.castSucc - ∑ b : Fin k, A i b * w b.castSucc -
        (if i = a then w (Fin.last k) else 0) := by
    intro w i
    have e1 : (M.transpose.mulVec w) i = ∑ b : Fin k, (v - A i b) * w b.castSucc +
        (if i = a then -1 else 0) * w (Fin.last k) := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last]
    have e2 : ∑ b : Fin k, (v - A i b) * w b.castSucc =
        v * ∑ b : Fin k, w b.castSucc - ∑ b : Fin k, A i b * w b.castSucc := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [e1, e2]
    split_ifs <;> ring
  have hc : ∀ w : Fin (k + 1) → ℝ, c ⬝ᵥ w = -w (Fin.last k) := by
    intro w
    simp [c, dotProduct, Fin.sum_univ_castSucc]
  by_cases hfeas : ∃ x : Fin m → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ r, (M.mulVec x) r ≤ c r
  · -- A second row strategy, positive at `a`, would be an equilibrium strategy against `ys`.
    obtain ⟨x, hx0, hx⟩ := hfeas
    have hxa : 1 ≤ x a := by
      have := hx (Fin.last k)
      rw [hM_last] at this
      simp only [c, Fin.lastCases_last] at this
      linarith
    have hs : 0 < ∑ i, x i :=
      lt_of_lt_of_le (by linarith) (single_le_sum (fun i _ => hx0 i) (mem_univ a))
    set s := ∑ i, x i
    set x' : Fin m → ℝ := fun i => x i / s
    have hx'0 : ∀ i, 0 ≤ x' i := fun i => div_nonneg (hx0 i) hs.le
    have hx'1 : ∑ i, x' i = 1 := by
      simp only [x', ← sum_div]
      exact div_self hs.ne'
    have hcol : ∀ b, v ≤ ∑ i, x' i * A i b := by
      intro b
      have h1 := hx b.castSucc
      rw [hM_cast] at h1
      simp only [c, Fin.lastCases_castSucc] at h1
      have h2 : ∑ i, x' i * A i b = (∑ i, x i * A i b) / s := by
        simp only [x', sum_div]
        exact sum_congr rfl fun i _ => by ring
      rw [h2, le_div_iff₀ hs]
      linarith
    set X := StdSimplex.ofWeights x' hx'0 hx'1
    have hval : bilinPayoff A X ys = v := by
      refine le_antisymm (hNE.1 X) ?_
      rw [bilinPayoff_eq_right]
      simp only [X, StdSimplex.ofWeights_weights]
      calc v = ∑ b, ys.weights b * v := by rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]
        _ ≤ ∑ b, ys.weights b * ∑ i, x' i * A i b :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcol b) (ys.weights_nonneg b)
    have hNE' : IsBimatrixNash A (fun i j => 1 - A i j) X ys := by
      refine (isBimatrixNash_one_sub_iff A X ys).2 ⟨fun i => ?_, fun b => ?_⟩
      · rw [hval]
        exact hrow i
      · rw [hval]
        simpa [X] using hcol b
    have h1 : X.weights a = x' a := StdSimplex.ofWeights_weights _ _ _ a
    rw [(huniq X ys hNE').1, ha] at h1
    have h2 : 0 < x' a := div_pos (by linarith) hs
    linarith
  · -- Farkas' lemma gives a second column strategy, against which `a` loses to the value.
    have hfar := (Matrix.exists_nonneg_mulVec_le_iff M c).not.1 hfeas
    push Not at hfar
    obtain ⟨w, hw0, hwM, hwc⟩ := hfar
    rw [hc] at hwc
    set y : Fin k → ℝ := fun b => w b.castSucc
    have hrow₀ : ∀ i, ∑ b, A i b * y b + (if i = a then w (Fin.last k) else 0) ≤
        v * ∑ b, y b := by
      intro i
      have := hwM i
      rw [hMt] at this
      linarith
    have hs : 0 < ∑ b, y b := by
      rcases (sum_nonneg fun b _ => hw0 b.castSucc : 0 ≤ ∑ b, y b).lt_or_eq with h | h
      · exact h
      · exfalso
        have hy0 : ∀ b, y b = 0 := fun b =>
          (sum_eq_zero_iff_of_nonneg fun b _ => hw0 b.castSucc).1 h.symm b (mem_univ b)
        have := hrow₀ a
        simp [hy0] at this
        linarith
    set s := ∑ b, y b
    set y' : Fin k → ℝ := fun b => y b / s
    have hy'0 : ∀ b, 0 ≤ y' b := fun b => div_nonneg (hw0 b.castSucc) hs.le
    have hy'1 : ∑ b, y' b = 1 := by
      simp only [y', ← sum_div]
      exact div_self hs.ne'
    have hrow' : ∀ i, ∑ b, A i b * y' b + (if i = a then w (Fin.last k) / s else 0) ≤ v := by
      intro i
      have h1 : ∑ b, A i b * y' b = (∑ b, A i b * y b) / s := by
        simp only [y', sum_div]
        exact sum_congr rfl fun b _ => by ring
      have h2 := hrow₀ i
      rw [h1]
      split_ifs with hi
      · rw [← add_div, div_le_iff₀ hs]
        simpa [hi] using h2
      · rw [add_zero, div_le_iff₀ hs]
        simpa [hi] using h2
    have hrow'' : ∀ i, ∑ b, A i b * y' b ≤ v := fun i => by
      have := hrow' i
      split_ifs at this
      · linarith [div_pos (by linarith : 0 < w (Fin.last k)) hs]
      · linarith
    set Y := StdSimplex.ofWeights y' hy'0 hy'1
    have hval : bilinPayoff A xs Y = v := by
      have h2 := hNE.2 Y
      rw [bilinPayoff_one_sub, bilinPayoff_one_sub, sub_le_sub_iff_left] at h2
      refine le_antisymm ?_ h2
      rw [bilinPayoff_eq_left]
      simp only [Y, StdSimplex.ofWeights_weights]
      calc ∑ i, xs.weights i * ∑ b, A i b * y' b ≤ ∑ i, xs.weights i * v :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow'' i) (xs.weights_nonneg i)
        _ = v := by rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]
    have hNE' : IsBimatrixNash A (fun i j => 1 - A i j) xs Y := by
      refine (isBimatrixNash_one_sub_iff A xs Y).2 ⟨fun i => ?_, fun b => ?_⟩
      · rw [hval]
        simpa [Y] using hrow'' i
      · rw [hval]
        exact hcolv b
    have hY : ∀ b, ys.weights b = y' b := fun b => by
      rw [← (huniq xs Y hNE').2]
      exact StdSimplex.ofWeights_weights _ _ _ b
    have h2 : ∑ b, A a b * y' b + w (Fin.last k) / s ≤ v := by simpa using hrow' a
    simp only [← hY] at h2
    linarith [div_pos (by linarith : 0 < w (Fin.last k)) hs]

end Unique

/-! ### Limit points -/

section Limit

open Finset Real
open MathlibExt.GameTheory.LemkeHowsonWanted (bilinPayoff bilinPayoff_eq_left bilinPayoff_eq_right)

-- A column strategy whose pure row replies earn the value on the support of the row strategy of
-- the unique equilibrium is the column strategy of the equilibrium: mixing a little of it into
-- that strategy keeps an equilibrium, by strict complementarity.
private theorem eq_of_equalizes {m k : ℕ} {A : Fin m → Fin k → ℝ} {xs : StdSimplex ℝ (Fin m)}
    {ys : StdSimplex ℝ (Fin k)} (hNE : IsBimatrixNash A (fun i j => 1 - A i j) xs ys)
    (huniq : ∀ x y, IsBimatrixNash A (fun i j => 1 - A i j) x y → x = xs ∧ y = ys)
    {yb : Fin k → ℝ} (hyb0 : ∀ b, 0 ≤ yb b) (hyb1 : ∑ b, yb b = 1)
    (hyb : ∀ a, 0 < xs.weights a → ∑ b, A a b * yb b = bilinPayoff A xs ys) (b : Fin k) :
    yb b = ys.weights b := by
  obtain ⟨-, hcol⟩ := (isBimatrixNash_one_sub_iff A xs ys).1 hNE
  set v := bilinPayoff A xs ys
  have hmix : ∀ (l : ℝ) a, ∑ b, A a b * ((1 - l) * ys.weights b + l * yb b) =
      (1 - l) * ∑ b, A a b * ys.weights b + l * ∑ b, A a b * yb b := by
    intro l a
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring
  have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ),
      ∀ a, ∑ b, A a b * ((1 - l) * ys.weights b + l * yb b) ≤ v := by
    refine eventually_all.2 fun a => ?_
    rcases (xs.weights_nonneg a).lt_or_eq with ha | ha
    · refine Eventually.of_forall fun l => ?_
      rw [hmix, row_eq_of_pos hNE ha, hyb a ha]
      exact le_of_eq (by ring)
    · have hlt := lt_of_unique hNE huniq ha.symm
      have hcont : Tendsto
          (fun l : ℝ => (1 - l) * ∑ b, A a b * ys.weights b + l * ∑ b, A a b * yb b)
          (𝓝[>] 0) (𝓝 (∑ b, A a b * ys.weights b)) := by
        have hc : Continuous fun l : ℝ =>
            (1 - l) * ∑ b, A a b * ys.weights b + l * ∑ b, A a b * yb b := by fun_prop
        have := hc.tendsto 0
        simp only [sub_zero, one_mul, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with l hl
      rw [hmix]
      exact hl.le
  obtain ⟨l, hl, hl0, hl1⟩ := (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  set yl : Fin k → ℝ := fun b => (1 - l) * ys.weights b + l * yb b with hyl
  have hyl0 : ∀ b, 0 ≤ yl b := fun b =>
    add_nonneg (mul_nonneg (by linarith) (ys.weights_nonneg b)) (mul_nonneg hl0.le (hyb0 b))
  have hyl1 : ∑ b, yl b = 1 := by
    simp only [yl, sum_add_distrib, ← mul_sum, StdSimplex.total_of_fintype, hyb1]
    ring
  set Y := StdSimplex.ofWeights yl hyl0 hyl1
  have hval : bilinPayoff A xs Y = v := by
    rw [bilinPayoff_eq_left]
    simp only [Y, StdSimplex.ofWeights_weights]
    calc ∑ a, xs.weights a * ∑ b, A a b * yl b = ∑ a, xs.weights a * v :=
          sum_congr rfl fun a _ => by
            rcases (xs.weights_nonneg a).lt_or_eq with ha | ha
            · rw [hyl, hmix, row_eq_of_pos hNE ha, hyb a ha]
              ring
            · rw [← ha, zero_mul, zero_mul]
      _ = v := by rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]
  have hNE' : IsBimatrixNash A (fun i j => 1 - A i j) xs Y := by
    refine (isBimatrixNash_one_sub_iff A xs Y).2 ⟨fun a => ?_, fun b => ?_⟩
    · rw [hval]
      simpa [Y, hyl] using hl a
    · rw [hval]
      exact hcol b
  have h1 : Y.weights b = yl b := StdSimplex.ofWeights_weights _ _ _ b
  rw [(huniq xs Y hNE').2, hyl] at h1
  have h2 : l * (yb b - ys.weights b) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hl0.ne'
  · linarith

-- **Limit points.** A pair of mixed strategies whose supports contain those of the unique
-- equilibrium, and at which each player's pure replies are equal on that player's support, is
-- the equilibrium.
private theorem eq_of_limit {m k : ℕ} {A : Fin m → Fin k → ℝ} {xs : StdSimplex ℝ (Fin m)}
    {ys : StdSimplex ℝ (Fin k)} (hNE : IsBimatrixNash A (fun i j => 1 - A i j) xs ys)
    (huniq : ∀ x y, IsBimatrixNash A (fun i j => 1 - A i j) x y → x = xs ∧ y = ys)
    {xb : Fin m → ℝ} {yb : Fin k → ℝ} (hxb0 : ∀ a, 0 ≤ xb a) (hxb1 : ∑ a, xb a = 1)
    (hyb0 : ∀ b, 0 ≤ yb b) (hyb1 : ∑ b, yb b = 1) (hsx : ∀ a, 0 < xs.weights a → 0 < xb a)
    (hsy : ∀ b, 0 < ys.weights b → 0 < yb b)
    (hfx : ∀ a a', 0 < xb a → 0 < xb a' → ∑ b, A a b * yb b = ∑ b, A a' b * yb b)
    (hfy : ∀ b b', 0 < yb b → 0 < yb b' → ∑ a, xb a * A a b = ∑ a, xb a * A a b') :
    (∀ a, xb a = xs.weights a) ∧ ∀ b, yb b = ys.weights b := by
  obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < xb a := by
    by_contra hne
    push Not at hne
    have : ∑ a, xb a ≤ 0 := sum_nonpos fun a _ => hne a
    linarith
  obtain ⟨b₀, hb₀⟩ : ∃ b, 0 < yb b := by
    by_contra hne
    push Not at hne
    have : ∑ b, yb b ≤ 0 := sum_nonpos fun b _ => hne b
    linarith
  set c := ∑ b, A a₀ b * yb b
  set d := ∑ a, xb a * A a b₀
  have hc : ∀ a, 0 < xb a → ∑ b, A a b * yb b = c := fun a ha => hfx a a₀ ha ha₀
  have hd : ∀ b, 0 < yb b → ∑ a, xb a * A a b = d := fun b hb => hfy b b₀ hb hb₀
  have avg_c : ∀ u : Fin m → ℝ, (∀ a, 0 ≤ u a) → ∑ a, u a = 1 → (∀ a, 0 < u a → 0 < xb a) →
      ∑ a, u a * ∑ b, A a b * yb b = c := by
    intro u hu0 hu1 hsupp
    calc ∑ a, u a * ∑ b, A a b * yb b = ∑ a, u a * c := sum_congr rfl fun a _ => by
          rcases (hu0 a).lt_or_eq with h | h
          · rw [hc a (hsupp a h)]
          · rw [← h, zero_mul, zero_mul]
      _ = c := by rw [← sum_mul, hu1, one_mul]
  have avg_d : ∀ w : Fin k → ℝ, (∀ b, 0 ≤ w b) → ∑ b, w b = 1 → (∀ b, 0 < w b → 0 < yb b) →
      ∑ b, w b * ∑ a, xb a * A a b = d := by
    intro w hw0 hw1 hsupp
    calc ∑ b, w b * ∑ a, xb a * A a b = ∑ b, w b * d := sum_congr rfl fun b _ => by
          rcases (hw0 b).lt_or_eq with h | h
          · rw [hd b (hsupp b h)]
          · rw [← h, zero_mul, zero_mul]
      _ = d := by rw [← sum_mul, hw1, one_mul]
  set X := StdSimplex.ofWeights xb hxb0 hxb1
  set Y := StdSimplex.ofWeights yb hyb0 hyb1
  have e1 : bilinPayoff A X Y = c := by
    rw [bilinPayoff_eq_left]
    simpa [X, Y] using avg_c xb hxb0 hxb1 fun a h => h
  have e2 : bilinPayoff A X Y = d := by
    rw [bilinPayoff_eq_right]
    simpa [X, Y] using avg_d yb hyb0 hyb1 fun b h => h
  have e3 : bilinPayoff A xs Y = c := by
    rw [bilinPayoff_eq_left]
    simpa [Y] using avg_c _ (fun a => xs.weights_nonneg a) xs.total_of_fintype hsx
  have e4 : bilinPayoff A X ys = d := by
    rw [bilinPayoff_eq_right]
    simpa [X] using avg_d _ (fun b => ys.weights_nonneg b) ys.total_of_fintype hsy
  have h1 := hNE.2 Y
  rw [bilinPayoff_one_sub, bilinPayoff_one_sub, sub_le_sub_iff_left] at h1
  have h2 := hNE.1 X
  have hcv : c = bilinPayoff A xs ys := by linarith
  have hdv : d = bilinPayoff A xs ys := by linarith
  refine ⟨fun a => eq_of_equalizes (isBimatrixNash_swap_iff.2 hNE)
    (fun y x hyx => (huniq x y (isBimatrixNash_swap_iff.1 hyx)).symm) hxb0 hxb1
    (fun b hb => ?_) a,
    eq_of_equalizes hNE huniq hyb0 hyb1 fun a ha => (hc a (hsx a ha)).trans hcv⟩
  rw [bilinPayoff_one_sub, bilinPayoff_transpose, ← hdv, ← hd b (hsy b hb)]
  simp only [sub_mul, one_mul, sum_sub_distrib, hxb1]
  exact congrArg _ (sum_congr rfl fun a _ => mul_comm _ _)

-- Along a convergent subsequence of a run, the secondary iterates converge to the same limit,
-- and the losses of two actions in the support of the limit become equal.
private theorem IsPlayerRun.limit {d : ℕ} [NeZero d] {η : ℝ} {p ℓ : ℕ → Fin d → ℝ}
    (h : IsPlayerRun η p ℓ) (hη : 0 < η)
    (h1 : Tendsto (fun t => ∑ a, |zhat η p ℓ (t + 1) a - p t a|) atTop (𝓝 0))
    (h2 : Tendsto (fun t => ∑ a, |p t a - zhat η p ℓ t a|) atTop (𝓝 0))
    {θ : ℕ → ℕ} (hθ : Tendsto θ atTop atTop) {pb : Fin d → ℝ}
    (hlim : Tendsto (fun k => p (θ k)) atTop (𝓝 pb)) :
    (∀ a, 0 ≤ pb a) ∧ ∑ a, pb a = 1 ∧
      (∀ a, Tendsto (fun k => zhat η p ℓ (θ k + 1) a) atTop (𝓝 (pb a))) ∧
      ∀ a a', 0 < pb a → 0 < pb a' →
        Tendsto (fun k => ℓ (θ k + 1) a - ℓ (θ k + 1) a') atTop (𝓝 0) := by
  have hco : ∀ a, Tendsto (fun k => p (θ k) a) atTop (𝓝 (pb a)) := fun a =>
    tendsto_pi_nhds.1 hlim a
  have coord : ∀ (f : ℕ → Fin d → ℝ), Tendsto (fun t => ∑ a, |f t a|) atTop (𝓝 0) →
      ∀ a, Tendsto (fun t => f t a) atTop (𝓝 0) := fun f hf a =>
    squeeze_zero_norm (fun t => (Real.norm_eq_abs _).trans_le
      (single_le_sum (f := fun a => |f t a|) (fun _ _ => abs_nonneg _) (mem_univ a))) hf
  have c1 := coord (fun t a => zhat η p ℓ (t + 1) a - p t a) h1
  have c2 := coord (fun t a => p t a - zhat η p ℓ t a) h2
  have hh1 : ∀ a, Tendsto (fun k => zhat η p ℓ (θ k + 1) a) atTop (𝓝 (pb a)) := fun a => by
    simpa using ((c1 a).comp hθ).add (hco a)
  have hh0 : ∀ a, Tendsto (fun k => zhat η p ℓ (θ k) a) atTop (𝓝 (pb a)) := fun a => by
    simpa using (hco a).sub ((c2 a).comp hθ)
  refine ⟨fun a => ge_of_tendsto' (hco a) fun k => (h.pos_all _ a).le, ?_, hh1, ?_⟩
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun a _ => hco a) ?_
    simp only [h.sum_all]
    exact tendsto_const_nhds
  · intro a a' ha ha'
    have hlog : ∀ t, ℓ (t + 1) a - ℓ (t + 1) a' =
        ((log (zhat η p ℓ t a) - log (zhat η p ℓ t a')) -
          (log (zhat η p ℓ (t + 1) a) - log (zhat η p ℓ (t + 1) a'))) / η := by
      intro t
      rw [h.hat_succ t, log_expWeight (h.hat_pos t), log_expWeight (h.hat_pos t)]
      field_simp
      ring
    have := ((((hh0 a).log ha.ne').sub ((hh0 a').log ha'.ne')).sub
      (((hh1 a).log ha.ne').sub ((hh1 a').log ha'.ne'))).div_const η
    simp only [sub_self, zero_div] at this
    exact this.congr fun k => (hlog (θ k)).symm

-- **Last-iterate convergence** of optimistic Hedge with step size `0 < η ≤ 1/8` from any
-- positive start, in the game `(A, 1 - A)` with entries in `[0, 1]` and a unique Nash equilibrium.
private theorem IsPairRun.tendsto {m k : ℕ} [NeZero m] [NeZero k] {A : Fin m → Fin k → ℝ}
    (hA : ∀ a b, 0 ≤ A a b ∧ A a b ≤ 1) {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    {x : ℕ → Fin m → ℝ} {y : ℕ → Fin k → ℝ} {lx : ℕ → Fin m → ℝ} {ly : ℕ → Fin k → ℝ}
    (h : IsPairRun A η x y lx ly) {xs : StdSimplex ℝ (Fin m)} {ys : StdSimplex ℝ (Fin k)}
    (hNE : IsBimatrixNash A (fun i j => 1 - A i j) xs ys)
    (huniq : ∀ x y, IsBimatrixNash A (fun i j => 1 - A i j) x y → x = xs ∧ y = ys) :
    Tendsto (fun t => (x t, y t)) atTop (𝓝 ((fun a => xs.weights a), fun b => ys.weights b)) := by
  obtain ⟨s1x, s2x, s1y, s2y, hcross⟩ := h.potential hA hη.le hη8 hNE
  set B := hedgePot η xs ys x y lx ly 0
  have hlowx : ∀ a, 0 < xs.weights a → ∀ t, exp (-B / xs.weights a) ≤ zhat η x lx (t + 1) a := by
    intro a ha t
    refine exp_le_of_cross_le (fun a => xs.weights_nonneg a) (h.row.hat_pos _)
      (le_one_of_sum (h.row.hat_pos _) (h.row.hat_sum _)) ?_ ha
    linarith [hcross t,
      cross_nonneg (fun b => ys.weights_nonneg b) (h.col.hat_pos (t + 1)) (h.col.hat_sum _)]
  have hlowy : ∀ b, 0 < ys.weights b → ∀ t, exp (-B / ys.weights b) ≤ zhat η y ly (t + 1) b := by
    intro b hb t
    refine exp_le_of_cross_le (fun b => ys.weights_nonneg b) (h.col.hat_pos _)
      (le_one_of_sum (h.col.hat_pos _) (h.col.hat_sum _)) ?_ hb
    linarith [hcross t,
      cross_nonneg (fun a => xs.weights_nonneg a) (h.row.hat_pos (t + 1)) (h.row.hat_sum _)]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hK : IsCompact (Set.Icc (0 : Fin m → ℝ) 1 ×ˢ Set.Icc (0 : Fin k → ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ n, (x (ns n), y (ns n)) ∈ Set.Icc (0 : Fin m → ℝ) 1 ×ˢ Set.Icc (0 : Fin k → ℝ) 1 :=
    fun n => ⟨⟨fun a => (h.row.pos_all _ a).le,
      fun a => le_one_of_sum (h.row.pos_all _) (h.row.sum_all _) a⟩,
      ⟨fun b => (h.col.pos_all _ b).le,
      fun b => le_one_of_sum (h.col.pos_all _) (h.col.sum_all _) b⟩⟩
  obtain ⟨⟨xb, yb⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨φ, ?_⟩
  have hθ : Tendsto (ns ∘ φ) atTop atTop := hns.comp hφ.tendsto_atTop
  have hlimx : Tendsto (fun k => x ((ns ∘ φ) k)) atTop (𝓝 xb) :=
    (continuous_fst.tendsto _).comp hlim
  have hlimy : Tendsto (fun k => y ((ns ∘ φ) k)) atTop (𝓝 yb) :=
    (continuous_snd.tendsto _).comp hlim
  obtain ⟨hxb0, hxb1, hhx, hfx⟩ := h.row.limit hη s1x s2x hθ hlimx
  obtain ⟨hyb0, hyb1, hhy, hfy⟩ := h.col.limit hη s1y s2y hθ hlimy
  have hsx : ∀ a, 0 < xs.weights a → 0 < xb a := fun a ha =>
    lt_of_lt_of_le (exp_pos _) (ge_of_tendsto' (hhx a) fun k => hlowx a ha _)
  have hsy : ∀ b, 0 < ys.weights b → 0 < yb b := fun b hb =>
    lt_of_lt_of_le (exp_pos _) (ge_of_tendsto' (hhy b) fun k => hlowy b hb _)
  have hfx' : ∀ a a', 0 < xb a → 0 < xb a' → ∑ b, A a b * yb b = ∑ b, A a' b * yb b := by
    intro a a' ha ha'
    have hl : Tendsto (fun k => lx ((ns ∘ φ) k + 1) a - lx ((ns ∘ φ) k + 1) a') atTop
        (𝓝 (∑ b, yb b * (1 - A a b) - ∑ b, yb b * (1 - A a' b))) := by
      simp only [h.row_loss]
      exact (tendsto_finsetSum _ fun b _ => (tendsto_pi_nhds.1 hlimy b).mul_const _).sub
        (tendsto_finsetSum _ fun b _ => (tendsto_pi_nhds.1 hlimy b).mul_const _)
    have he := tendsto_nhds_unique hl (hfx a a' ha ha')
    have e : ∀ a, ∑ b, yb b * (1 - A a b) = 1 - ∑ b, A a b * yb b := fun a => by
      simp only [mul_sub, mul_one, sum_sub_distrib, hyb1]
      congr 1
      exact sum_congr rfl fun b _ => mul_comm _ _
    rw [e, e] at he
    linarith
  have hfy' : ∀ b b', 0 < yb b → 0 < yb b' → ∑ a, xb a * A a b = ∑ a, xb a * A a b' := by
    intro b b' hb hb'
    have hl : Tendsto (fun k => ly ((ns ∘ φ) k + 1) b - ly ((ns ∘ φ) k + 1) b') atTop
        (𝓝 (∑ a, xb a * A a b - ∑ a, xb a * A a b')) := by
      simp only [h.col_loss]
      exact (tendsto_finsetSum _ fun a _ => (tendsto_pi_nhds.1 hlimx a).mul_const _).sub
        (tendsto_finsetSum _ fun a _ => (tendsto_pi_nhds.1 hlimx a).mul_const _)
    have he := tendsto_nhds_unique hl (hfy b b' hb hb')
    linarith
  obtain ⟨hx', hy'⟩ := eq_of_limit hNE huniq hxb0 hxb1 hyb0 hyb1 hsx hsy hfx' hfy'
  rw [show ((fun a => xs.weights a), fun b => ys.weights b) = (xb, yb) from
    Prod.ext (funext fun a => (hx' a).symm) (funext fun b => (hy' b).symm)]
  exact hlim

end Limit

/-! ### The two-player game -/

section Game

open Finset

private theorem pureCost_zero {n : Fin 2 → ℕ} (A : Fin (n 0) → Fin (n 1) → ℝ)
    (cost : Fin 2 → (∀ i, Fin (n i)) → ℝ) (hrow : ∀ s, cost 0 s = 1 - A (s 0) (s 1))
    (σ : ∀ i, Fin (n i) → ℝ) (a : Fin (n 0)) :
    pureCost cost σ 0 a = ∑ b, σ 1 b * (1 - A a b) := by
  have he : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [pureCost, ← (piFinTwoEquiv fun i => Fin (n i)).symm.sum_comp, Fintype.sum_prod_type]
  simp [MathlibExt.GameTheory.CorrelatedEquilibrium.othersWeight, he, hrow,
    piFinTwoEquiv_symm_apply]

private theorem pureCost_one {n : Fin 2 → ℕ} (A : Fin (n 0) → Fin (n 1) → ℝ)
    (cost : Fin 2 → (∀ i, Fin (n i)) → ℝ) (hcol : ∀ s, cost 1 s = A (s 0) (s 1))
    (σ : ∀ i, Fin (n i) → ℝ) (b : Fin (n 1)) :
    pureCost cost σ 1 b = ∑ a, σ 0 a * A a b := by
  have he : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [pureCost, ← (piFinTwoEquiv fun i => Fin (n i)).symm.sum_comp, Fintype.sum_prod_type]
  simp [MathlibExt.GameTheory.CorrelatedEquilibrium.othersWeight, he, hcol,
    piFinTwoEquiv_symm_apply]

-- In the two-player game of the theorems below, two runs of optimistic Hedge with step size
-- `0 < η ≤ 1/8` that start with uniform play converge to the unique Nash equilibrium.
private theorem tendsto_of_uniform {n : Fin 2 → ℕ} [∀ i, NeZero (n i)]
    {A : Fin (n 0) → Fin (n 1) → ℝ} {cost : Fin 2 → (∀ i, Fin (n i)) → ℝ}
    (hcost : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1)
    (hrow : ∀ s, cost 0 s = 1 - A (s 0) (s 1)) (hcol : ∀ s, cost 1 s = A (s 0) (s 1))
    {xs : StdSimplex ℝ (Fin (n 0))} {ys : StdSimplex ℝ (Fin (n 1))}
    (hunique : ∀ x y, IsBimatrixNash A (fun i j => 1 - A i j) x y ↔ x = xs ∧ y = ys)
    {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) {z ℓ : ℕ → ∀ i, Fin (n i) → ℝ}
    (hz0 : ∀ i a, z 0 i a = 1 / (n i : ℝ))
    (hrun : ∀ t i, ℓ (t + 1) i = pureCost cost (z t) i ∧
      z (t + 1) i = expWeight (z t i) fun a => -η * (2 * ℓ (t + 1) i a - ℓ t i a)) :
    Tendsto (fun t => (z t 0, z t 1)) atTop
      (𝓝 ((fun a => xs.weights a), fun b => ys.weights b)) := by
  have hpos : ∀ i a, 0 < z 0 i a := fun i a => by
    rw [hz0 i a]
    exact one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos _))
  have hsum : ∀ i, ∑ a, z 0 i a = 1 := fun i => by
    simp only [hz0 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne _))
  have hA : ∀ a b, 0 ≤ A a b ∧ A a b ≤ 1 := fun a b => by
    simpa [hcol, piFinTwoEquiv_symm_apply] using
      hcost 1 ((piFinTwoEquiv fun i => Fin (n i)).symm (a, b))
  have hrun' : IsPairRun A η (fun t => z t 0) (fun t => z t 1) (fun t => ℓ t 0) (fun t => ℓ t 1) :=
    { row := ⟨hpos 0, hsum 0, fun t => (hrun t 0).2⟩
      col := ⟨hpos 1, hsum 1, fun t => (hrun t 1).2⟩
      row_loss := fun t a => by rw [(hrun t 0).1, pureCost_zero A cost hrow]
      col_loss := fun t b => by rw [(hrun t 1).1, pureCost_one A cost hcol] }
  exact hrun'.tendsto hA hη hη8 ((hunique xs ys).2 ⟨rfl, rfl⟩) fun x y h => (hunique x y).1 h

end Game

/-- **Last-iterate convergence of optimistic Hedge for step sizes up to one eighth.** Let $A$ be
a matrix with entries in $[0,1]$ and nonempty finite row and column sets. At a pure profile
$(i,j)$ the row cost is $1-A_{ij}$ and the column cost is $A_{ij}$, so for mixed strategies $x$ of
the row player and $y$ of the column player, the row player maximizes $x^\top A y$ and the column
player minimizes it. Assume there is a unique Nash equilibrium $(x^\star,y^\star)$, not
necessarily fully mixed. Let $0<\eta\le 1/8$, and let both players run optimistic Hedge at rate
$\eta$, starting with uniform play and zero previous loss: in each round, compute each action's
expected cost against the current opposing strategy; if its current and previous costs are $u$
and $v$, multiply its current weight by $\exp(-\eta(2u-v))$, then normalize each player's
weights. Then the pair of the players' mixed strategies converges to $(x^\star,y^\star)$.

Sources:
- Derived here, after [C.-Y. Wei, C.-W. Lee, M. Zhang and H. Luo, *Linear Last-iterate
  Convergence in Constrained Saddle-point Optimization* (§3, Lemma 1; §4, Eq. (3) and Theorem 3;
  App. D.1, Lemma 13)][wei2021linear]. Their Theorem 3 gives a linear rate for matrices with
  entries in $[-1,1]$ and for runs whose first update is a plain multiplicative-weights step from
  uniform play; this theorem takes costs in $[0,1]$ and zero previous loss, and gives no rate.
- [C. Daskalakis and I. Panageas, *Last-Iterate Convergence: Zero-Sum Games and Constrained
  Min-Max Optimization* (Theorem 2.7)][daskalakis2019last]: last-iterate convergence for real
  matrices with a unique equilibrium, for small enough step sizes that may change once, from
  uniform play that repeats the initial profile. -/
public theorem optimisticHedge_tendsto_of_unique_of_le (n : Fin 2 → ℕ) [∀ i, NeZero (n i)]
    (A : Fin (n 0) → Fin (n 1) → ℝ) (cost : Fin 2 → (∀ i, Fin (n i)) → ℝ)
    (hcost : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1)
    (hrow : ∀ s, cost 0 s = 1 - A (s 0) (s 1)) (hcol : ∀ s, cost 1 s = A (s 0) (s 1))
    (xs : StdSimplex ℝ (Fin (n 0))) (ys : StdSimplex ℝ (Fin (n 1)))
    (hunique : ∀ x y, IsBimatrixNash A (fun i j => 1 - A i j) x y ↔ x = xs ∧ y = ys)
    (η : ℝ) (hη : 0 < η) (hη8 : η ≤ 1 / 8) :
    Tendsto (fun t => ((optimisticHedge 2 n cost hcost η hη).1.1 t 0,
        (optimisticHedge 2 n cost hcost η hη).1.1 t 1)) atTop
      (𝓝 ((fun a => xs.weights a), fun b => ys.weights b)) :=
  have h := (optimisticHedge 2 n cost hcost η hη).2
  tendsto_of_uniform hcost hrow hcol hunique hη hη8 h.2.1 fun t i =>
    ⟨h.2.2.2.1 t i, h.2.2.2.2.2.2.1 t i⟩

/-- **Last-iterate convergence for optimistic Hedge with zero previous loss.** Let $A$ be a
matrix with entries in $[0,1]$ and nonempty finite row and column sets. At a pure profile
$(i,j)$ the row cost is $1-A_{ij}$ and the column cost is $A_{ij}$. Thus the row player
maximizes $x^\top A y$ and the column player minimizes it. Assume there is a unique Nash
equilibrium $(x^\star,y^\star)$, not necessarily fully mixed.

The target is the following: there is $\eta_0>0$ such that for every $0<\eta<\eta_0$ there
are a round $T\ge0$ and a rate $\eta'>0$ for which every run described below converges in
its last iterate to $(x^\star,y^\star)$. Through round $T$, both the profiles and the losses
agree with `optimisticHedge` at rate $\eta$, which starts with uniform play and zero previous
loss. From round $T$ onward, compute each action's expected cost against the current opposing
strategy. If its current and previous costs are $u$ and $v$, multiply its current weight by
$\exp(-\eta'(2u-v))$, then normalize each player's weights.

Source for comparison: Daskalakis and Panageas, *Last-Iterate Convergence: Zero-Sum Games
and Constrained Min-Max Optimization*, ITCS 2019, Theorems 1 and 5; see also
arXiv:1807.04252v5, Theorem 2.7. Their uniform initialization repeats the initial profile.
The source does not prove convergence for the initialization stated here: the zero previous
loss doubles the first loss in the exponent. Their extension to interior starting profiles
allows the permissible rate to depend on those profiles. -/
public theorem optimisticHedge_tendsto_of_unique (n : Fin 2 → ℕ) [∀ i, NeZero (n i)]
    (A : Fin (n 0) → Fin (n 1) → ℝ) (cost : Fin 2 → (∀ i, Fin (n i)) → ℝ)
    (hcost : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1)
    (hrow : ∀ s, cost 0 s = 1 - A (s 0) (s 1)) (hcol : ∀ s, cost 1 s = A (s 0) (s 1))
    (xs : StdSimplex ℝ (Fin (n 0))) (ys : StdSimplex ℝ (Fin (n 1)))
    (hunique : ∀ x y, IsBimatrixNash A (fun i j => 1 - A i j) x y ↔ x = xs ∧ y = ys) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) (hη : 0 < η), η < η₀ →
      ∃ (T : ℕ) (η' : ℝ), 0 < η' ∧
        ∀ (z : ℕ → ∀ i, Fin (n i) → ℝ) (ℓ : ℕ → ∀ i, Fin (n i) → ℝ),
          (∀ t, t ≤ T → z t = (optimisticHedge 2 n cost hcost η hη).1.1 t ∧
            ℓ t = (optimisticHedge 2 n cost hcost η hη).1.2 t) →
          (∀ t, T ≤ t → ∀ i, ℓ (t + 1) i = pureCost cost (z t) i ∧
            z (t + 1) i = expWeight (z t i) fun a => -η' * (2 * ℓ (t + 1) i a - ℓ t i a)) →
          Tendsto (fun t => (z t 0, z t 1)) atTop
            (𝓝 ((fun a => xs.weights a), fun b => ys.weights b)) := by
  refine ⟨1 / 8, by norm_num, fun η hη hη8 => ⟨0, η, hη, fun z ℓ hz hrun => ?_⟩⟩
  refine tendsto_of_uniform hcost hrow hcol hunique hη hη8.le (fun i a => ?_)
    fun t i => hrun t (Nat.zero_le t) i
  rw [(hz 0 le_rfl).1]
  exact (optimisticHedge 2 n cost hcost η hη).2.2.1 i a

end WantedExt.GameTheory.OptimisticHedgeLastIterate
