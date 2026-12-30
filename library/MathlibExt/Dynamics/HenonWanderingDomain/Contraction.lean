/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Contracting nearest neighbour systems on the integers

A system of equations `x n = G n (x (n - 1)) (x n) (x (n + 1))`, `n : ℤ`, whose maps contract a
nonempty bounded complete set, has a solution, and the influence of a change of the equations on the
solution decays exponentially with the distance.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Dynamics.HenonWanderingDomain

variable {V : Type*} [PseudoMetricSpace V]

/-- `G` is a nearest neighbour system on `ℤ` which maps the set `B`, of diameter at most `D`, to
itself and is Lipschitz with constant `κ` on it. -/
structure IsNeighborContraction (B : Set V) (D κ : ℝ) (G : ℤ → V → V → V → V) : Prop where
  /-- Two points of `B` are at distance at most `D`. -/
  dist_le : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D
  /-- Every equation of the system maps `B` to itself. -/
  mapsTo : ∀ n, ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, G n a b c ∈ B
  /-- Every equation of the system is Lipschitz on `B` with constant `κ`, for the maximum of the
  distances of the three arguments. -/
  lipschitz : ∀ n, ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ a' ∈ B, ∀ b' ∈ B, ∀ c' ∈ B,
    dist (G n a b c) (G n a' b' c') ≤ κ * max (dist a a') (max (dist b b') (dist c c'))

/-- `x` solves the nearest neighbour system `G` inside `B`: every `x n` lies in `B` and equals
`G n (x (n - 1)) (x n) (x (n + 1))`. -/
def IsNeighborSolution (B : Set V) (G : ℤ → V → V → V → V) (x : ℤ → V) : Prop :=
  (∀ n, x n ∈ B) ∧ ∀ n, x n = G n (x (n - 1)) (x n) (x (n + 1))

/-- Existence for contracting nearest neighbour systems: a system satisfying `IsNeighborContraction`
with `0 ≤ κ < 1` on a nonempty closed subset `B` of a complete metric space has a solution inside
`B`. -/
theorem IsNeighborContraction.exists_solution {W : Type*} [MetricSpace W] [CompleteSpace W]
    {B : Set W} {D κ : ℝ} {G : ℤ → W → W → W → W}
    (h : IsNeighborContraction B D κ G) (hB : IsClosed B) (hne : B.Nonempty) (hκ0 : 0 ≤ κ)
    (hκ : κ < 1) : ∃ x, IsNeighborSolution B G x := by
  obtain ⟨v, hv⟩ := hne
  let y : ℕ → ℤ → W := fun k => Nat.rec (fun _ => v)
    (fun _ y n => G n (y (n - 1)) (y n) (y (n + 1))) k
  have hy : ∀ k n, y (k + 1) n = G n (y k (n - 1)) (y k n) (y k (n + 1)) := fun _ _ => rfl
  have hyB : ∀ k n, y k n ∈ B := by
    intro k
    induction k with
    | zero => exact fun _ => hv
    | succ k ih => exact fun n => h.mapsTo n _ (ih _) _ (ih _) _ (ih _)
  have hdist : ∀ k n, dist (y k n) (y (k + 1) n) ≤ D * κ ^ k := by
    intro k
    induction k with
    | zero => exact fun n => by simpa using h.dist_le _ (hyB 0 n) _ (hyB 1 n)
    | succ k ih =>
      intro n
      rw [hy k n, hy (k + 1) n]
      have hl := h.lipschitz n (y k (n - 1)) (hyB k _) (y k n) (hyB k _) (y k (n + 1)) (hyB k _)
        (y (k + 1) (n - 1)) (hyB (k + 1) _) (y (k + 1) n) (hyB (k + 1) _) (y (k + 1) (n + 1))
        (hyB (k + 1) _)
      refine hl.trans ?_
      calc _ ≤ κ * (D * κ ^ k) := by
            gcongr
            exact max_le (ih _) (max_le (ih _) (ih _))
        _ = _ := by ring
  have hcau : ∀ n, CauchySeq fun k => y k n := fun n =>
    cauchySeq_of_le_geometric κ D hκ fun k => hdist k n
  choose x hx using fun n => cauchySeq_tendsto_of_complete (hcau n)
  have hxB : ∀ n, x n ∈ B := fun n =>
    hB.mem_of_tendsto (hx n) (Eventually.of_forall fun k => hyB k n)
  refine ⟨x, hxB, fun n => ?_⟩
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hx n)) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun k => κ * max (dist (y k (n - 1)) (x (n - 1)))
      (max (dist (y k n) (x n)) (dist (y k (n + 1)) (x (n + 1))))) atTop (𝓝 0) := by
    have h1 := fun j => tendsto_iff_dist_tendsto_zero.mp (hx j)
    simpa using ((h1 (n - 1)).max ((h1 n).max (h1 (n + 1)))).const_mul κ
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hlim
  rw [hy k n]
  exact h.lipschitz n _ (hyB k _) _ (hyB k _) _ (hyB k _) _ (hxB _) _ (hxB _) _ (hxB _)

/-- Exponential decay of influence. Let `G` satisfy `IsNeighborContraction` with `0 ≤ κ < 1`, let
`x` solve `G` and `x'` solve `G'` inside `B`, and let `η ≥ 0`. If on `B` the two systems differ by
at most `η` at all sites at distance less than `d` from `n₀`, then `x` and `x'` differ at `n₀` by at
most `D * κ ^ d + η / (1 - κ)`. The system `G'` need not be a contraction. -/
theorem IsNeighborContraction.dist_solution_le {B : Set V} {D κ : ℝ} {G G' : ℤ → V → V → V → V}
    (h : IsNeighborContraction B D κ G) (hκ0 : 0 ≤ κ) (hκ : κ < 1) {x x' : ℤ → V}
    (hx : IsNeighborSolution B G x) (hx' : IsNeighborSolution B G' x') {n₀ : ℤ} {d : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hG : ∀ n, |n - n₀| < d → ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B,
      dist (G n a b c) (G' n a b c) ≤ η) :
    dist (x n₀) (x' n₀) ≤ D * κ ^ d + η / (1 - κ) := by
  have hη' : 0 ≤ η / (1 - κ) := div_nonneg hη (by linarith)
  have hη'' : κ * (η / (1 - κ)) + η = η / (1 - κ) := by
    have : (1 - κ) ≠ 0 := by linarith
    field_simp
    ring
  have key : ∀ j : ℕ, ∀ n : ℤ, |n - n₀| + j ≤ d →
      dist (x n) (x' n) ≤ D * κ ^ j + η / (1 - κ) := by
    intro j
    induction j with
    | zero =>
      intro n _
      have := h.dist_le _ (hx.1 n) _ (hx'.1 n)
      simp only [pow_zero, mul_one]
      linarith
    | succ j ih =>
      intro n hn
      push_cast at hn
      have h1 : |n - 1 - n₀| + j ≤ d := by
        have : |n - 1 - n₀| ≤ |n - n₀| + 1 := by
          have := abs_sub (n - n₀) 1
          rw [abs_one] at this
          rwa [show n - 1 - n₀ = n - n₀ - 1 by ring]
        omega
      have h2 : |n + 1 - n₀| + j ≤ d := by
        have : |n + 1 - n₀| ≤ |n - n₀| + 1 := by
          have := abs_add_le (n - n₀) 1
          rw [abs_one] at this
          rwa [show n + 1 - n₀ = n - n₀ + 1 by ring]
        omega
      have h3 := ih (n - 1) h1
      have h4 := ih n (by omega)
      have h5 := ih (n + 1) h2
      rw [hx.2 n, hx'.2 n]
      calc dist (G n (x (n - 1)) (x n) (x (n + 1))) (G' n (x' (n - 1)) (x' n) (x' (n + 1)))
          ≤ dist (G n (x (n - 1)) (x n) (x (n + 1))) (G n (x' (n - 1)) (x' n) (x' (n + 1))) +
            dist (G n (x' (n - 1)) (x' n) (x' (n + 1)))
              (G' n (x' (n - 1)) (x' n) (x' (n + 1))) := dist_triangle _ _ _
        _ ≤ κ * (D * κ ^ j + η / (1 - κ)) + η := by
          refine add_le_add ((h.lipschitz n _ (hx.1 _) _ (hx.1 _) _ (hx.1 _) _ (hx'.1 _) _
            (hx'.1 _) _ (hx'.1 _)).trans ?_)
            (hG n (by have := abs_nonneg (n - n₀); omega) _ (hx'.1 _) _ (hx'.1 _) _ (hx'.1 _))
          gcongr
          exact max_le h3 (max_le h4 h5)
        _ = D * κ ^ (j + 1) + (κ * (η / (1 - κ)) + η) := by ring
        _ = _ := by rw [hη'']
  simpa using key d n₀ (by simp)

end MathlibExt.Dynamics.HenonWanderingDomain
