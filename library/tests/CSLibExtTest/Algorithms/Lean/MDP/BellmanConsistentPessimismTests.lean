/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanConsistentPessimism

/-!
# Tests for Bellman-consistent pessimism

A two-state, two-action example with discount `1/2` and initial state `0`, where every number
below is exact.

* The Markov decision process `M`: action `a` moves to state `a`; the reward is `0` in state `0`
  and `1/2`, `1` for the actions `0`, `1` in state `1`.
* The policies `π0` (always action `0`) and `π1` (always action `1`), with values
  `V^{π0} = (0, 1/2)` and `V^{π1} = (1, 2)`, so `J(π0) = 0` and `J(π1) = 1`.
* The class `F = {f0, f1, h}`: the action values `f0 = Q^{π0}` and `f1 = Q^{π1}` and a third
  function `h`. At `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`, `f0` is `0`, `1/4`, `1/2`, `5/4`, `f1` is
  `1/2`, `1`, `1`, `2` and `h` is `2`, `0`, `0`, `1`.
* The dataset `D` of the two tuples `(0, 1, 0, 1)` and `(1, 1, 1, 1)`, which `M` can produce.

The losses `𝓛(f', f, π; D)`, for `f'` running over `f0`, `f1`, `h`, are `0`, `9/16`, `1/16`
(`f = f0`), `1/16`, `1/4`, `1/4` (`f = f1`) and `1/16`, `1`, `0` (`f = h`) under `π0`, and
`9/64`, `9/64`, `25/64` (`f = f0`), `9/16`, `0`, `1` (`f = f1`) and `1/16`, `1/4`, `1/4`
(`f = h`) under `π1`. So the empirical Bellman errors of `f0`, `f1`, `h` are `0`, `3/16`, `0`
under `π0` and `0`, `0`, `3/16` under `π1`.

With the threshold `ε = 1/8`, and also with `ε = 0`, the version spaces are `{f0, h}` for `π0`
and `{f0, f1}` for `π1`. The values `f(0, π)` there range over `{0, 2}` for `π0` and `{1/4, 1}`
for `π1`, so the pessimistic values are `0` and `1/4`, the output is `π1`, and `π0` is not an
output. A rule ranking the policies by the maximum over the version space would pick `π0`
(`2 > 1`), and one ranking them by the minimum over the whole class would not separate them
(both minima are `0`). The widths are `2` for `π0` and `3/4` for `π1`, and the bounds of
`IsBellmanConsistentPessimism.expect_fmin_le_and_sub_le_width` read `0 ≤ 0` and `-1 ≤ 2` for
`π0` and `1/4 ≤ 1` and `0 ≤ 3/4` for `π1`.

An empty version space: for the class `G = {g0, g1}`, under `π0` each function's targets are
fitted exactly by the other function, so `𝓔(g0, π0) = 𝓔(g1, π0) = 1`. With `ε = 1/2` the
version space of `π0` is empty, while that of `π1` contains `g0`, and no policy is an output.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.BellmanConsistentPessimismTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.BellmanConsistentPessimism

/-! ## General facts -/

-- With a negative threshold every version space is empty.
example {S A : Type*} [Fintype A] {n : ℕ} (γ ε : ℝ) (hε : ε < 0) (D : Fin n → S × A × ℝ × S)
    (F : Finset (S × A → ℝ)) (hF : F.Nonempty) (π : StochasticPolicy S A) :
    versionSpace γ D F hF ε π = ∅ := by
  ext f
  simp only [mem_versionSpace, Finset.notMem_empty, iff_false, not_and, not_le]
  exact fun hf => hε.trans_le (bellmanError_nonneg hf π)

-- The losses are nonnegative, so `𝓔(f, π; D) ≤ 𝓛(f, f, π; D)`.
example {S A : Type*} [Fintype A] {n : ℕ} (γ : ℝ) (D : Fin n → S × A × ℝ × S)
    (F : Finset (S × A → ℝ)) (hF : F.Nonempty) (f : S × A → ℝ) (π : StochasticPolicy S A) :
    bellmanError γ D F hF f π ≤ loss γ D f f π :=
  sub_le_self _ (Finset.le_inf' _ _ fun g _ => loss_nonneg g f π)

-- The minimum in `𝓔` is attained: `𝓔(f, π; D) = 𝓛(f, f, π; D) - 𝓛(f', f, π; D)` for some
-- `f' ∈ F`.
example {S A : Type*} [Fintype A] {n : ℕ} (γ : ℝ) (D : Fin n → S × A × ℝ × S)
    (F : Finset (S × A → ℝ)) (hF : F.Nonempty) (f : S × A → ℝ) (π : StochasticPolicy S A) :
    ∃ f' ∈ F, bellmanError γ D F hF f π = loss γ D f f π - loss γ D f' f π := by
  obtain ⟨f', hf', h⟩ := exists_mem_loss_eq_inf' (γ := γ) (D := D) (hF := hF) f π
  exact ⟨f', hf', by rw [bellmanError, h]⟩

-- The empty dataset has loss `0`, so every empirical Bellman error is `0`.
example {S A : Type*} [Fintype A] (γ : ℝ) (D : Fin 0 → S × A × ℝ × S) (F : Finset (S × A → ℝ))
    (hF : F.Nonempty) (f' f : S × A → ℝ) (π : StochasticPolicy S A) :
    loss γ D f' f π = 0 ∧ bellmanError γ D F hF f π = 0 := by
  simp [bellmanError, loss]

/-! ## The model -/

/-- Two states and two actions: action `a` moves to state `a`; the reward is `0` in state `0`, and
`1/2` and `1` for the actions `0` and `1` in state `1`. -/
noncomputable def M : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := ![![0, 0], ![1 / 2, 1]] s a
  prob _ a s' := if s' = a then 1 else 0

theorem M_stochastic : M.Stochastic :=
  ⟨fun _ _ _ => by simp only [M]; split_ifs <;> norm_num, fun _ a => by simp [M]⟩

theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

/-- The policy that always takes action `0`. -/
noncomputable def π0 : StochasticPolicy (Fin 2) (Fin 2) := StochasticPolicy.ofDet fun _ => 0

/-- The policy that always takes action `1`. -/
noncomputable def π1 : StochasticPolicy (Fin 2) (Fin 2) := StochasticPolicy.ofDet fun _ => 1

theorem expect_ofDet (σ : Fin 2 → Fin 2) (f : Fin 2 × Fin 2 → ℝ) (s : Fin 2) :
    (StochasticPolicy.ofDet σ).expect f s = f (s, σ s) := by
  simp [StochasticPolicy.expect, StochasticPolicy.ofDet_prob]

theorem expect_π0 (f : Fin 2 × Fin 2 → ℝ) : π0.expect f 0 = f (0, 0) := expect_ofDet _ f 0

theorem expect_π1 (f : Fin 2 × Fin 2 → ℝ) : π1.expect f 0 = f (0, 1) := expect_ofDet _ f 0

theorem π0_ne_π1 : π0 ≠ π1 := by
  intro h
  have h00 := congrArg (fun π : StochasticPolicy (Fin 2) (Fin 2) => π.prob 0 0) h
  simp [π0, π1, StochasticPolicy.ofDet_prob] at h00

/-- The class `{π0, π1}` of policies. -/
noncomputable def pols : Finset (StochasticPolicy (Fin 2) (Fin 2)) := by
  classical exact {π0, π1}

theorem mem_pols {π : StochasticPolicy (Fin 2) (Fin 2)} : π ∈ pols ↔ π = π0 ∨ π = π1 := by
  simp [pols]

/-- The action value of `π0`: `0`, `1/4`, `1/2`, `5/4` at `(0, 0)`, `(0, 1)`, `(1, 0)`,
`(1, 1)`. -/
noncomputable def f0 : Fin 2 × Fin 2 → ℝ := fun p => ![![0, 1 / 4], ![1 / 2, 5 / 4]] p.1 p.2

/-- The action value of `π1`: `1/2`, `1`, `1`, `2` at `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
noncomputable def f1 : Fin 2 × Fin 2 → ℝ := fun p => ![![1 / 2, 1], ![1, 2]] p.1 p.2

/-- A third function: `2`, `0`, `0`, `1` at `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
noncomputable def h : Fin 2 × Fin 2 → ℝ := fun p => ![![2, 0], ![0, 1]] p.1 p.2

-- The three functions differ at `(0, 0)`, so `F` has three elements.
theorem f0_ne_f1 : f0 ≠ f1 := fun e => by
  have e00 := congrFun e (0, 0)
  norm_num [f0, f1] at e00

theorem f0_ne_h : f0 ≠ h := fun e => by
  have e00 := congrFun e (0, 0)
  norm_num [f0, h] at e00

theorem f1_ne_h : f1 ≠ h := fun e => by
  have e00 := congrFun e (0, 0)
  norm_num [f1, h] at e00

/-- The class `{f0, f1, h}` of functions. -/
noncomputable def F : Finset (Fin 2 × Fin 2 → ℝ) := by
  classical exact {f0, f1, h}

theorem mem_F {f : Fin 2 × Fin 2 → ℝ} : f ∈ F ↔ f = f0 ∨ f = f1 ∨ f = h := by
  simp [F]

theorem F_nonempty : F.Nonempty := ⟨f0, mem_F.2 (Or.inl rfl)⟩

theorem inf'_F (g : (Fin 2 × Fin 2 → ℝ) → ℝ) :
    F.inf' F_nonempty g = min (g f0) (min (g f1) (g h)) := by
  classical
  simp [F]

/-- The tuples `(0, 1, 0, 1)` and `(1, 1, 1, 1)`. -/
noncomputable def D : Fin 2 → Fin 2 × Fin 2 × ℝ × Fin 2 := ![(0, 1, 0, 1), (1, 1, 1, 1)]

-- Both tuples have next state `1`, so the loss reads `f` only at `(1, σ 1)`.
theorem loss_D (f' f : Fin 2 × Fin 2 → ℝ) (σ : Fin 2 → Fin 2) :
    loss (1 / 2) D f' f (StochasticPolicy.ofDet σ) =
      ((f' (0, 1) - 1 / 2 * f (1, σ 1)) ^ 2 + (f' (1, 1) - 1 - 1 / 2 * f (1, σ 1)) ^ 2) / 2 := by
  simp only [loss, D, Fin.sum_univ_two, expect_ofDet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat]
  ring

/-! ## The losses and the empirical Bellman errors -/

theorem loss_f0_f0_π0 : loss (1 / 2) D f0 f0 π0 = 0 := by norm_num [π0, loss_D, f0]
theorem loss_f1_f0_π0 : loss (1 / 2) D f1 f0 π0 = 9 / 16 := by norm_num [π0, loss_D, f0, f1]
theorem loss_h_f0_π0 : loss (1 / 2) D h f0 π0 = 1 / 16 := by norm_num [π0, loss_D, f0, h]
theorem loss_f0_f1_π0 : loss (1 / 2) D f0 f1 π0 = 1 / 16 := by norm_num [π0, loss_D, f0, f1]
theorem loss_f1_f1_π0 : loss (1 / 2) D f1 f1 π0 = 1 / 4 := by norm_num [π0, loss_D, f1]
theorem loss_h_f1_π0 : loss (1 / 2) D h f1 π0 = 1 / 4 := by norm_num [π0, loss_D, f1, h]
theorem loss_f0_h_π0 : loss (1 / 2) D f0 h π0 = 1 / 16 := by norm_num [π0, loss_D, f0, h]
theorem loss_f1_h_π0 : loss (1 / 2) D f1 h π0 = 1 := by norm_num [π0, loss_D, f1, h]
theorem loss_h_h_π0 : loss (1 / 2) D h h π0 = 0 := by norm_num [π0, loss_D, h]
theorem loss_f0_f0_π1 : loss (1 / 2) D f0 f0 π1 = 9 / 64 := by norm_num [π1, loss_D, f0]
theorem loss_f1_f0_π1 : loss (1 / 2) D f1 f0 π1 = 9 / 64 := by norm_num [π1, loss_D, f0, f1]
theorem loss_h_f0_π1 : loss (1 / 2) D h f0 π1 = 25 / 64 := by norm_num [π1, loss_D, f0, h]
theorem loss_f0_f1_π1 : loss (1 / 2) D f0 f1 π1 = 9 / 16 := by norm_num [π1, loss_D, f0, f1]
theorem loss_f1_f1_π1 : loss (1 / 2) D f1 f1 π1 = 0 := by norm_num [π1, loss_D, f1]
theorem loss_h_f1_π1 : loss (1 / 2) D h f1 π1 = 1 := by norm_num [π1, loss_D, f1, h]
theorem loss_f0_h_π1 : loss (1 / 2) D f0 h π1 = 1 / 16 := by norm_num [π1, loss_D, f0, h]
theorem loss_f1_h_π1 : loss (1 / 2) D f1 h π1 = 1 / 4 := by norm_num [π1, loss_D, f1, h]
theorem loss_h_h_π1 : loss (1 / 2) D h h π1 = 1 / 4 := by norm_num [π1, loss_D, h]

theorem bellmanError_f0_π0 : bellmanError (1 / 2) D F F_nonempty f0 π0 = 0 := by
  norm_num [bellmanError, inf'_F, loss_f0_f0_π0, loss_f1_f0_π0, loss_h_f0_π0]

theorem bellmanError_f1_π0 : bellmanError (1 / 2) D F F_nonempty f1 π0 = 3 / 16 := by
  norm_num [bellmanError, inf'_F, loss_f0_f1_π0, loss_f1_f1_π0, loss_h_f1_π0]

theorem bellmanError_h_π0 : bellmanError (1 / 2) D F F_nonempty h π0 = 0 := by
  norm_num [bellmanError, inf'_F, loss_f0_h_π0, loss_f1_h_π0, loss_h_h_π0]

theorem bellmanError_f0_π1 : bellmanError (1 / 2) D F F_nonempty f0 π1 = 0 := by
  norm_num [bellmanError, inf'_F, loss_f0_f0_π1, loss_f1_f0_π1, loss_h_f0_π1]

theorem bellmanError_f1_π1 : bellmanError (1 / 2) D F F_nonempty f1 π1 = 0 := by
  norm_num [bellmanError, inf'_F, loss_f0_f1_π1, loss_f1_f1_π1, loss_h_f1_π1]

theorem bellmanError_h_π1 : bellmanError (1 / 2) D F F_nonempty h π1 = 3 / 16 := by
  norm_num [bellmanError, inf'_F, loss_f0_h_π1, loss_f1_h_π1, loss_h_h_π1]

-- The minimum in `𝓔(f1, π0)` is attained at `f0`.
example : loss (1 / 2) D f0 f1 π0 = F.inf' F_nonempty fun g => loss (1 / 2) D g f1 π0 := by
  norm_num [inf'_F, loss_f0_f1_π0, loss_f1_f1_π0, loss_h_f1_π0]

/-! ## The version spaces -/

-- At a threshold `ε` with `0 ≤ ε < 3/16`, the version space of `π0` is `{f0, h}`.
theorem mem_versionSpace_π0 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 3 / 16) :
    ∀ f, f ∈ versionSpace (1 / 2) D F F_nonempty ε π0 ↔ f = f0 ∨ f = h := by
  intro f
  rw [mem_versionSpace, mem_F]
  constructor
  · rintro ⟨rfl | rfl | rfl, hle⟩
    · exact Or.inl rfl
    · rw [bellmanError_f1_π0] at hle
      linarith
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by rw [bellmanError_f0_π0]; exact h0⟩
    · exact ⟨Or.inr (Or.inr rfl), by rw [bellmanError_h_π0]; exact h0⟩

-- At such a threshold, the version space of `π1` is `{f0, f1}`.
theorem mem_versionSpace_π1 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 3 / 16) :
    ∀ f, f ∈ versionSpace (1 / 2) D F F_nonempty ε π1 ↔ f = f0 ∨ f = f1 := by
  intro f
  rw [mem_versionSpace, mem_F]
  constructor
  · rintro ⟨rfl | rfl | rfl, hle⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [bellmanError_h_π1] at hle
      linarith
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by rw [bellmanError_f0_π1]; exact h0⟩
    · exact ⟨Or.inr (Or.inl rfl), by rw [bellmanError_f1_π1]; exact h0⟩

-- The threshold `ε = 1/8` used below, and `ε = 0`, where the inequality `𝓔 ≤ ε` keeps the
-- functions of error `0`.
theorem versionSpace_π0 :
    ∀ f, f ∈ versionSpace (1 / 2) D F F_nonempty (1 / 8) π0 ↔ f = f0 ∨ f = h :=
  mem_versionSpace_π0 (by norm_num) (by norm_num)

theorem versionSpace_π1 :
    ∀ f, f ∈ versionSpace (1 / 2) D F F_nonempty (1 / 8) π1 ↔ f = f0 ∨ f = f1 :=
  mem_versionSpace_π1 (by norm_num) (by norm_num)

example :
    versionSpace (1 / 2) D F F_nonempty 0 π0 = versionSpace (1 / 2) D F F_nonempty (1 / 8) π0 := by
  ext f
  rw [mem_versionSpace_π0 le_rfl (by norm_num), versionSpace_π0]

example :
    versionSpace (1 / 2) D F F_nonempty 0 π1 = versionSpace (1 / 2) D F F_nonempty (1 / 8) π1 := by
  ext f
  rw [mem_versionSpace_π1 le_rfl (by norm_num), versionSpace_π1]

-- The version space of `π0` misses `f1`, and that of `π1` misses `h`.
example : f1 ∉ versionSpace (1 / 2) D F F_nonempty (1 / 8) π0 := by
  rw [versionSpace_π0]
  rintro (e | e)
  · exact f0_ne_f1 e.symm
  · exact f1_ne_h e

example : h ∉ versionSpace (1 / 2) D F F_nonempty (1 / 8) π1 := by
  rw [versionSpace_π1]
  rintro (e | e)
  · exact f0_ne_h e.symm
  · exact f1_ne_h e.symm

/-! ## The pessimistic choice at `ε = 1/8` -/

/-- The maximizers of the run: `h` at `π0`, and `f1`, the maximizer for `π1`, at every other
policy. -/
noncomputable def fmax (π : StochasticPolicy (Fin 2) (Fin 2)) : Fin 2 × Fin 2 → ℝ := by
  classical exact if π = π0 then h else f1

theorem fmax_π0 : fmax π0 = h := by simp [fmax]

theorem fmax_π1 : fmax π1 = f1 := by simp [fmax, π0_ne_π1.symm]

-- `π1`, with the minimizer `f0` for both policies, is an output.
theorem isBellmanConsistentPessimism_π1 :
    IsBellmanConsistentPessimism (1 / 2) 0 pols F F_nonempty D (1 / 8) π1 (fun _ => f0) fmax := by
  refine ⟨mem_pols.2 (Or.inr rfl), ?_, ?_, ?_, ?_, ?_⟩
  · rintro π hπ
    rcases mem_pols.1 hπ with rfl | rfl
    · exact (versionSpace_π0 f0).2 (Or.inl rfl)
    · exact (versionSpace_π1 f0).2 (Or.inl rfl)
  · rintro π hπ f hf
    rcases mem_pols.1 hπ with rfl | rfl
    · rcases (versionSpace_π0 f).1 hf with rfl | rfl
      · exact le_rfl
      · norm_num [expect_π0, f0, h]
    · rcases (versionSpace_π1 f).1 hf with rfl | rfl
      · exact le_rfl
      · norm_num [expect_π1, f0, f1]
  · rintro π hπ
    rcases mem_pols.1 hπ with rfl | rfl
    · rw [fmax_π0]
      exact (versionSpace_π0 h).2 (Or.inr rfl)
    · rw [fmax_π1]
      exact (versionSpace_π1 f1).2 (Or.inr rfl)
  · rintro π hπ f hf
    rcases mem_pols.1 hπ with rfl | rfl
    · rw [fmax_π0]
      rcases (versionSpace_π0 f).1 hf with rfl | rfl
      · norm_num [expect_π0, f0, h]
      · exact le_rfl
    · rw [fmax_π1]
      rcases (versionSpace_π1 f).1 hf with rfl | rfl
      · norm_num [expect_π1, f0, f1]
      · exact le_rfl
  · rintro π hπ
    rcases mem_pols.1 hπ with rfl | rfl
    · norm_num [expect_π0, expect_π1, f0]
    · exact le_rfl

-- The pessimistic values are `0` for `π0` and `1/4` for `π1`, the minima of `f(0, π)` over the
-- version spaces.
example : π0.expect f0 0 = 0 ∧ π1.expect f0 0 = 1 / 4 := by
  norm_num [expect_π0, expect_π1, f0]

example : π1.expect f0 0 = (versionSpace (1 / 2) D F F_nonempty (1 / 8) π1).inf'
    ⟨f0, (versionSpace_π1 f0).2 (Or.inl rfl)⟩ fun f => π1.expect f 0 :=
  isBellmanConsistentPessimism_π1.expect_fmin_eq_inf' (mem_pols.2 (Or.inr rfl))

-- The maxima of `f(0, π)` over the version spaces are `2` for `π0` and `1` for `π1`, so ranking
-- the policies by them would pick `π0`.
example : π0.expect (fmax π0) 0 = (versionSpace (1 / 2) D F F_nonempty (1 / 8) π0).sup'
    ⟨fmax π0, isBellmanConsistentPessimism_π1.fmax_mem π0 (mem_pols.2 (Or.inl rfl))⟩
      fun f => π0.expect f 0 :=
  isBellmanConsistentPessimism_π1.expect_fmax_eq_sup' (mem_pols.2 (Or.inl rfl))

example : π0.expect (fmax π0) 0 = 2 ∧ π1.expect (fmax π1) 0 = 1 := by
  rw [fmax_π0, fmax_π1, expect_π0, expect_π1]
  norm_num [h, f1]

-- Ranking the policies by the minimum of `f(0, π)` over the whole class would not separate them:
-- both minima are `0`.
example : F.inf' F_nonempty (fun f => π0.expect f 0) = 0 ∧
    F.inf' F_nonempty (fun f => π1.expect f 0) = 0 := by
  norm_num [inf'_F, expect_π0, expect_π1, f0, f1, h]

-- The widths are `2` for `π0` and `3/4` for `π1`.
example : π0.expect (fmax π0 - f0) 0 = 2 ∧ π1.expect (fmax π1 - f0) 0 = 3 / 4 := by
  rw [fmax_π0, fmax_π1, expect_π0, expect_π1]
  norm_num [f0, f1, h]

-- `π0`, with pessimistic value `0`, is not an output, whatever minimizers and maximizers are
-- given.
theorem not_isBellmanConsistentPessimism_π0 (fmin fmax' : StochasticPolicy (Fin 2) (Fin 2) →
    Fin 2 × Fin 2 → ℝ) :
    ¬ IsBellmanConsistentPessimism (1 / 2) 0 pols F F_nonempty D (1 / 8) π0 fmin fmax' := by
  intro hrun
  have hπ0 : π0 ∈ pols := mem_pols.2 (Or.inl rfl)
  have hπ1 : π1 ∈ pols := mem_pols.2 (Or.inr rfl)
  have hmin := hrun.fmin_le π0 hπ0 f0 ((versionSpace_π0 f0).2 (Or.inl rfl))
  have hmem := (versionSpace_π1 _).1 (hrun.fmin_mem π1 hπ1)
  have hle := hrun.le_output π1 hπ1
  rw [expect_π0 f0] at hmin
  rw [expect_π1] at hle
  rcases hmem with e | e <;> rw [e] at hle <;> norm_num [f0, f1] at hle hmin <;> linarith

-- So every output is `π1`.
example (πhat : StochasticPolicy (Fin 2) (Fin 2))
    (fmin fmax' : StochasticPolicy (Fin 2) (Fin 2) → Fin 2 × Fin 2 → ℝ)
    (hrun : IsBellmanConsistentPessimism (1 / 2) 0 pols F F_nonempty D (1 / 8) πhat fmin fmax') :
    πhat = π1 := by
  rcases mem_pols.1 hrun.output_mem with rfl | rfl
  · exact absurd hrun (not_isBellmanConsistentPessimism_π0 fmin fmax')
  · rfl

/-! ## The values, and the lower bounds and regret bounds -/

theorem stochValue_π0 :
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 = ![0, 1 / 2] := by
  refine (eq_stochValue M_stochastic half_nonneg half_lt_one π0 fun s => ?_).symm
  fin_cases s <;> norm_num [π0, StochasticPolicy.ofDet_prob, qValue, M]

theorem stochValue_π1 :
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 = ![1, 2] := by
  refine (eq_stochValue M_stochastic half_nonneg half_lt_one π1 fun s => ?_).symm
  fin_cases s <;> norm_num [π1, StochasticPolicy.ofDet_prob, qValue, M]

theorem stochQValue_π0 :
    Function.uncurry (stochQValue M_stochastic half_nonneg half_lt_one π0) = f0 := by
  funext ⟨s, a⟩
  simp only [Function.uncurry_apply_pair, stochQValue, qValue, stochValue_π0]
  fin_cases s <;> fin_cases a <;> norm_num [M, f0]

theorem stochQValue_π1 :
    Function.uncurry (stochQValue M_stochastic half_nonneg half_lt_one π1) = f1 := by
  funext ⟨s, a⟩
  simp only [Function.uncurry_apply_pair, stochQValue, qValue, stochValue_π1]
  fin_cases s <;> fin_cases a <;> norm_num [M, f1]

-- `J(π0) = 0` and `J(π1) = 1`.
example : stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 = 0 := by
  rw [stochValue_π0]
  simp

example : stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 = 1 := by
  rw [stochValue_π1]
  simp

-- The hypothesis `Q^π ∈ F_{π,ε}` holds for both policies.
theorem stochQValue_mem_versionSpace :
    ∀ π ∈ pols, Function.uncurry (stochQValue M_stochastic half_nonneg half_lt_one π) ∈
      versionSpace (1 / 2) D F F_nonempty (1 / 8) π := by
  rintro π hπ
  rcases mem_pols.1 hπ with rfl | rfl
  · rw [stochQValue_π0]
    exact (versionSpace_π0 f0).2 (Or.inl rfl)
  · rw [stochQValue_π1]
    exact (versionSpace_π1 f1).2 (Or.inr rfl)

-- For the comparator `π0`, the bounds read `0 ≤ 0`, which is tight, and `0 - 1 ≤ 2`.
example : π0.expect f0 0 ≤ stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 ∧
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 -
        stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 ≤
      π0.expect (fmax π0 - f0) 0 :=
  isBellmanConsistentPessimism_π1.expect_fmin_le_and_sub_le_width M_stochastic half_nonneg
    half_lt_one stochQValue_mem_versionSpace (mem_pols.2 (Or.inl rfl))

example : stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 -
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 = -1 := by
  rw [stochValue_π0, stochValue_π1]
  norm_num

-- For the comparator `π1`, they read `1/4 ≤ 1` and `1 - 1 ≤ 3/4`.
example : π1.expect f0 0 ≤ stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 ∧
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 -
        stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 ≤
      π1.expect (fmax π1 - f0) 0 :=
  isBellmanConsistentPessimism_π1.expect_fmin_le_and_sub_le_width M_stochastic half_nonneg
    half_lt_one stochQValue_mem_versionSpace (mem_pols.2 (Or.inr rfl))

-- The lower bound needs no output: the minimum of `f(0, π0)` over the version space of `π0` is
-- at most `J(π0)`.
example : (versionSpace (1 / 2) D F F_nonempty (1 / 8) π0).inf'
    ⟨_, stochQValue_mem_versionSpace π0 (mem_pols.2 (Or.inl rfl))⟩ (fun f => π0.expect f 0) ≤
      stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 :=
  inf'_versionSpace_le_stochValue M_stochastic half_nonneg half_lt_one
    (stochQValue_mem_versionSpace π0 (mem_pols.2 (Or.inl rfl)))

/-! ## An empty version space -/

/-- `0`, `0`, `2`, `1` at `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
noncomputable def g0 : Fin 2 × Fin 2 → ℝ := fun p => ![![0, 0], ![2, 1]] p.1 p.2

/-- `0`, `1`, `0`, `2` at `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
noncomputable def g1 : Fin 2 × Fin 2 → ℝ := fun p => ![![0, 1], ![0, 2]] p.1 p.2

/-- The class `{g0, g1}` of functions. -/
noncomputable def G : Finset (Fin 2 × Fin 2 → ℝ) := by
  classical exact {g0, g1}

theorem mem_G {f : Fin 2 × Fin 2 → ℝ} : f ∈ G ↔ f = g0 ∨ f = g1 := by
  simp [G]

theorem G_nonempty : G.Nonempty := ⟨g0, mem_G.2 (Or.inl rfl)⟩

theorem inf'_G (g : (Fin 2 × Fin 2 → ℝ) → ℝ) : G.inf' G_nonempty g = min (g g0) (g g1) := by
  classical
  simp [G]

-- Under `π0`, the targets of `g0` are `(1, 2)`, which `g1` fits exactly, and those of `g1` are
-- `(0, 1)`, which `g0` fits exactly; so both empirical Bellman errors are `1`.
theorem bellmanError_g0_π0 : bellmanError (1 / 2) D G G_nonempty g0 π0 = 1 := by
  norm_num [bellmanError, inf'_G, π0, loss_D, g0, g1]

theorem bellmanError_g1_π0 : bellmanError (1 / 2) D G G_nonempty g1 π0 = 1 := by
  norm_num [bellmanError, inf'_G, π0, loss_D, g0, g1]

theorem versionSpace_G_π0 : versionSpace (1 / 2) D G G_nonempty (1 / 2) π0 = ∅ := by
  ext f
  simp only [mem_versionSpace, mem_G, Finset.notMem_empty, iff_false, not_and, not_le]
  rintro (rfl | rfl)
  · rw [bellmanError_g0_π0]; norm_num
  · rw [bellmanError_g1_π0]; norm_num

-- Under `π1`, `𝓛(g0, g0, π1; D) = 𝓛(g1, g0, π1; D) = 1/4`, so `𝓔(g0, π1) = 1/4 - 1/4 = 0`.
theorem loss_g0_g0_π1 : loss (1 / 2) D g0 g0 π1 = 1 / 4 := by norm_num [π1, loss_D, g0]
theorem loss_g1_g0_π1 : loss (1 / 2) D g1 g0 π1 = 1 / 4 := by norm_num [π1, loss_D, g0, g1]

theorem bellmanError_g0_π1 : bellmanError (1 / 2) D G G_nonempty g0 π1 = 0 := by
  norm_num [bellmanError, inf'_G, loss_g0_g0_π1, loss_g1_g0_π1]

-- So the version space of `π1` is not empty.
theorem g0_mem_versionSpace_G_π1 : g0 ∈ versionSpace (1 / 2) D G G_nonempty (1 / 2) π1 := by
  rw [mem_versionSpace, bellmanError_g0_π1]
  exact ⟨mem_G.2 (Or.inl rfl), by norm_num⟩

-- So no policy is an output: the rule does not skip the policy whose version space is empty.
example : ¬ ∃ πhat fmin fmax,
    IsBellmanConsistentPessimism (1 / 2) 0 pols G G_nonempty D (1 / 2) πhat fmin fmax := by
  rw [exists_isBellmanConsistentPessimism_iff]
  rintro ⟨-, hV⟩
  have h0 := hV π0 (mem_pols.2 (Or.inl rfl))
  rw [versionSpace_G_π0] at h0
  exact Finset.not_nonempty_empty h0

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.BellmanConsistentPessimismTest
