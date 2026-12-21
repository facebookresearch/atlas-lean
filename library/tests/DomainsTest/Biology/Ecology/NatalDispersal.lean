/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LevinsNetwork
import Domains.Biology.Ecology.NatalDispersal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks for the source–sink dichotomy in natal dispersal models -/

open Matrix
open Domains.Biology.Ecology.NatalDispersal

/-! ### The Mouquet–Loreau model -/

-- The Mouquet–Loreau metapopulation model on a finite set of patches `ι`: settlement survival
-- `s_i(x) = 1 - x`, fecundity `f_i(x) = b_i` and mortality `m_i(x) = μ_i`, for real `b`, `μ`.
private def mlS {ι : Type*} : ι → ℝ → ℝ := fun _ x => 1 - x

private def mlF {ι : Type*} (b : ι → ℝ) : ι → ℝ → ℝ := fun j _ => b j

private def mlM {ι : Type*} (μ : ι → ℝ) : ι → ℝ → ℝ := fun i _ => μ i

-- Its right-hand side is `(1 - u_i) ∑_j d_ij b_j u_j - μ_i u_i`, for every real `d`, `b`, `μ`, `u`.
example {ι : Type*} [Fintype ι] (d : Matrix ι ι ℝ) (b μ u : ι → ℝ) (i : ι) :
    field d mlS (mlF b) (mlM μ) u i = (1 - u i) * ∑ j, d i j * b j * u j - μ i * u i :=
  rfl

-- Its patch fitness is `b_i (1 - x) / μ_i`, with division by `0` read as `0`, for every real `b`,
-- `μ`, `x`.
example {ι : Type*} (b μ : ι → ℝ) (i : ι) (x : ℝ) :
    patchFitness mlS (mlF b) (mlM μ) i x = b i * (1 - x) / μ i := by
  simp only [patchFitness, mlS, mlF, mlM]
  ring

-- Its right-hand side is the network Levins field of `Domains.Biology.Ecology.LevinsNetwork` with
-- colonization matrix `d * diagonal b` and extinction rates `μ`, for every real `d`, `b`, `μ`, `u`.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Matrix ι ι ℝ) (b μ u : ι → ℝ) :
    field d mlS (mlF b) (mlM μ) u =
      MathlibExt.Biology.Ecology.LevinsNetwork.field (d * diagonal b) μ u := by
  funext i
  simp [field, MathlibExt.Biology.Ecology.LevinsNetwork.field, mlS, mlF, mlM, mulVec, dotProduct,
    mul_assoc]

/-! ### Every column-stochastic dispersal matrix satisfies the hypothesis on `d` -/

-- For `d ∈ Matrix.colStochastic ℝ ι` (assumption (A1) without irreducibility), every positive
-- equilibrium with `s_i(u_i) ≥ 0` and `m_i(u_i) > 0` has all fitnesses one or some on each side.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Matrix ι ι ℝ)
    (hd : d ∈ colStochastic ℝ ι) (s f m : ι → ℝ → ℝ) (u : ι → ℝ) (he : field d s f m u = 0)
    (hu : ∀ i, 0 < u i) (hs : ∀ i, 0 ≤ s i (u i)) (hm : ∀ i, 0 < m i (u i)) :
    (∀ i, patchFitness s f m i (u i) = 1) ∨
      ∃ i j, patchFitness s f m i (u i) < 1 ∧ 1 < patchFitness s f m j (u j) :=
  (source_sink_dichotomy d s f m).1 (sum_col_of_mem_colStochastic hd) u he hu hs hm

/-! ### A source–sink equilibrium -/

-- Two Mouquet–Loreau patches with `b = (3, 1)`, `μ = (1, 1)` and offspring spread evenly,
-- `d_ij = 1/2`, have the positive equilibrium `u = (1/2, 1/2)`.
private noncomputable def dEven : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

private lemma dEven_colSum : ∀ j, ∑ i, dEven i j = 1 := by
  intro j
  fin_cases j <;> norm_num [dEven, Fin.sum_univ_two]

private lemma sourceSink_field :
    field dEven mlS (mlF ![3, 1]) (mlM ![1, 1]) ![1 / 2, 1 / 2] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, dEven, mlS, mlF, mlM, Fin.sum_univ_two]

-- At this equilibrium patch `0` has fitness `3/2` and patch `1` has fitness `1/2` ...
private lemma sourceSink_fitness :
    patchFitness mlS (mlF ![3, 1]) (mlM ![1, 1]) 0 (1 / 2) = 3 / 2 ∧
      patchFitness mlS (mlF ![3, 1]) (mlM ![1, 1]) 1 (1 / 2) = 1 / 2 := by
  constructor <;> norm_num [patchFitness, mlS, mlF, mlM]

-- ... so the theorem's second alternative holds: patch `0` is a local source and patch `1` a local
-- sink at the equilibrium.
example : ∃ i j,
    patchFitness mlS (mlF ![3, 1]) (mlM ![1, 1]) i ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i) < 1 ∧
      1 < patchFitness mlS (mlF ![3, 1]) (mlM ![1, 1]) j ((![1 / 2, 1 / 2] : Fin 2 → ℝ) j) := by
  rcases (source_sink_dichotomy dEven mlS (mlF ![3, 1]) (mlM ![1, 1])).1 dEven_colSum _
      sourceSink_field (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num [mlS]) (fun i => by fin_cases i <;> norm_num [mlM])
    with h | h
  · have h0 := h 0
    norm_num [sourceSink_fitness.1] at h0
  · exact h

/-! ### An ideal free equilibrium -/

-- Two Mouquet–Loreau patches with `b = (2, 4)` and `μ = (1, 1)` have fitness `1` at their carrying
-- capacities `u = (1/2, 3/4)`.
private lemma idealFree_fitness :
    ∀ i, patchFitness mlS (mlF ![2, 4]) (mlM ![1, 1]) i ((![1 / 2, 3 / 4] : Fin 2 → ℝ) i) = 1 := by
  intro i
  fin_cases i <;> norm_num [patchFitness, mlS, mlF, mlM]

-- The column-stochastic `d = !![1/2, 1/6; 1/2, 5/6]` sends to each patch as many offspring as it
-- produces at `u = (1/2, 3/4)`, so `u` is an equilibrium, by the ideal free clause ...
private noncomputable def dIdealFree : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 6; 1 / 2, 5 / 6]

private lemma idealFree_field :
    field dIdealFree mlS (mlF ![2, 4]) (mlM ![1, 1]) ![1 / 2, 3 / 4] = 0 :=
  ((source_sink_dichotomy dIdealFree mlS (mlF ![2, 4]) (mlM ![1, 1])).2 _ idealFree_fitness).2
    (fun i => by fin_cases i <;> norm_num [dIdealFree, mlF, Fin.sum_univ_two])

-- ... directly too ...
example : field dIdealFree mlS (mlF ![2, 4]) (mlM ![1, 1]) ![1 / 2, 3 / 4] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, dIdealFree, mlS, mlF, mlM, Fin.sum_univ_two]

-- ... and the dichotomy at this positive equilibrium takes its first alternative.
example : (∀ i, patchFitness mlS (mlF ![2, 4]) (mlM ![1, 1]) i
      ((![1 / 2, 3 / 4] : Fin 2 → ℝ) i) = 1) ∨
    ∃ i j, patchFitness mlS (mlF ![2, 4]) (mlM ![1, 1]) i ((![1 / 2, 3 / 4] : Fin 2 → ℝ) i) < 1 ∧
      1 < patchFitness mlS (mlF ![2, 4]) (mlM ![1, 1]) j ((![1 / 2, 3 / 4] : Fin 2 → ℝ) j) :=
  (source_sink_dichotomy dIdealFree mlS (mlF ![2, 4]) (mlM ![1, 1])).1
    (fun j => by fin_cases j <;> norm_num [dIdealFree, Fin.sum_univ_two]) _ idealFree_field
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num [mlS])
    (fun i => by fin_cases i <;> norm_num [mlM])

-- With offspring spread evenly instead, patch `0` receives `2` offspring but produces `1`, so the
-- carrying capacities are no equilibrium, by the ideal free clause.
example : field dEven mlS (mlF ![2, 4]) (mlM ![1, 1]) ![1 / 2, 3 / 4] ≠ 0 := by
  rw [Ne, (source_sink_dichotomy dEven mlS (mlF ![2, 4]) (mlM ![1, 1])).2 _ idealFree_fitness]
  intro h
  have h0 := h 0
  norm_num [dEven, mlF, Fin.sum_univ_two] at h0

/-! ### The hypotheses of the dichotomy are needed -/

-- Columns summing to `1` are needed: with `d = !![2, 0; 0, 2]` (columns summing to `2`),
-- `s_i = f_i = 1` and `m_i = 2`, `u = (1, 1)` is a positive equilibrium where both patches have
-- fitness `1/2`.
private noncomputable def dDouble : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]

example : field dDouble (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2) ![1, 1] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, dDouble, Fin.sum_univ_two]

example : ¬ ((∀ i, patchFitness (fun _ _ => 1) (fun _ _ => 1) (fun (_ : Fin 2) _ => 2) i
      ((![1, 1] : Fin 2 → ℝ) i) = 1) ∨
    ∃ i j, patchFitness (fun _ _ => 1) (fun _ _ => 1) (fun (_ : Fin 2) _ => 2) i
        ((![1, 1] : Fin 2 → ℝ) i) < 1 ∧
      1 < patchFitness (fun _ _ => 1) (fun _ _ => 1) (fun (_ : Fin 2) _ => 2) j
        ((![1, 1] : Fin 2 → ℝ) j)) := by
  norm_num [patchFitness, Fin.forall_fin_two, Fin.exists_fin_two]

-- Positivity of `u` is needed: without dispersal (`d = 1`), Mouquet–Loreau patches with
-- `b = (2, 2)` and `μ = (1, 1)` have the equilibrium `u = (1/2, 0)`, where patch `0` has
-- fitness `1` and the empty patch `1` has fitness `2`.
example : field (1 : Matrix (Fin 2) (Fin 2) ℝ) mlS (mlF ![2, 2]) (mlM ![1, 1]) ![1 / 2, 0] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, mlS, mlF, mlM, Fin.sum_univ_two, one_fin_two]

example : ¬ ((∀ i, patchFitness mlS (mlF ![2, 2]) (mlM ![1, 1]) i
      ((![1 / 2, 0] : Fin 2 → ℝ) i) = 1) ∨
    ∃ i j, patchFitness mlS (mlF ![2, 2]) (mlM ![1, 1]) i ((![1 / 2, 0] : Fin 2 → ℝ) i) < 1 ∧
      1 < patchFitness mlS (mlF ![2, 2]) (mlM ![1, 1]) j ((![1 / 2, 0] : Fin 2 → ℝ) j)) := by
  norm_num [patchFitness, mlS, mlF, mlM, Fin.forall_fin_two, Fin.exists_fin_two]

-- `s_i(u_i) ≥ 0` is needed: with the swap `d = !![0, 1; 1, 0]` (columns summing to `1`),
-- `s = (-1, 1)`, `f = (1, -1)` and `m = (1, 1)`, `u = (1, 1)` is a positive equilibrium where both
-- patches have fitness `-1`.
private noncomputable def dSwap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private def sSwap : Fin 2 → ℝ → ℝ := fun i _ => ![-1, 1] i

private def fSwap : Fin 2 → ℝ → ℝ := fun i _ => ![1, -1] i

example : ∀ j, ∑ i, dSwap i j = 1 := by
  intro j
  fin_cases j <;> norm_num [dSwap, Fin.sum_univ_two]

example : field dSwap sSwap fSwap (fun _ _ => 1) ![1, 1] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, dSwap, sSwap, fSwap, Fin.sum_univ_two]

example : ¬ ((∀ i, patchFitness sSwap fSwap (fun _ _ => 1) i ((![1, 1] : Fin 2 → ℝ) i) = 1) ∨
    ∃ i j, patchFitness sSwap fSwap (fun _ _ => 1) i ((![1, 1] : Fin 2 → ℝ) i) < 1 ∧
      1 < patchFitness sSwap fSwap (fun _ _ => 1) j ((![1, 1] : Fin 2 → ℝ) j)) := by
  norm_num [patchFitness, sSwap, fSwap, Fin.forall_fin_two, Fin.exists_fin_two]

-- `m_i(u_i) > 0` is needed: with the swap `d`, `s = (1, 1)`, `f = (1, -1)` and `m = (-1, 1)`,
-- `u = (1, 1)` is a positive equilibrium where both patches have fitness `-1`.
private def mSwap : Fin 2 → ℝ → ℝ := fun i _ => ![-1, 1] i

example : field dSwap (fun _ _ => 1) fSwap mSwap ![1, 1] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, dSwap, fSwap, mSwap, Fin.sum_univ_two]

example : ¬ ((∀ i, patchFitness (fun _ _ => 1) fSwap mSwap i ((![1, 1] : Fin 2 → ℝ) i) = 1) ∨
    ∃ i j, patchFitness (fun _ _ => 1) fSwap mSwap i ((![1, 1] : Fin 2 → ℝ) i) < 1 ∧
      1 < patchFitness (fun _ _ => 1) fSwap mSwap j ((![1, 1] : Fin 2 → ℝ) j)) := by
  norm_num [patchFitness, fSwap, mSwap, Fin.forall_fin_two, Fin.exists_fin_two]
