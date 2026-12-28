/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.SteadyStateGraphs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for steady-state graphs of reaction-network ODE models

In these docstrings the states are numbered from $1$ ($x_1$, $x_2$) and the fluxes from $0$
($k_0, k_1, \dots$ and $G_0, G_1, \dots$).

For $k_0 \ge 0$ and $k_1, k_2 > 0$, the linear chain $\varnothing \to x_1 \to x_2 \to \varnothing$
with fluxes $k_0$, $k_1 x_1$ and $k_2 x_2$ has a steady-state form whose steady-state graph is the
single edge $x_1 \to x_2$. The graph is acyclic, the recursive steady state is
$(k_0/k_1, k_0/k_2)$, and the value of $x_2$ is obtained from the value of its head $x_1$.

For $k_0, k_1 > 0$, the reversible conversion $x_1 \rightleftharpoons x_2$ with fluxes $k_0 x_1$ and
$k_1 x_2$ has a steady-state form whose steady-state graph has a two-cycle. The conserved total
$x_1 + x_2$ makes the second steady-state equation redundant. When $x_1 \ne 0$, the first
equation holds exactly when $k_0 = k_1 x_2 / x_1$, and for nonnegative $k$ and $x$ that
expression, with $1/0$ read as $0$, is nonnegative. Taking $x_1$ as a free parameter with value
$a \ge 0$ and removing its edges leaves a graph with no directed cycle, and the recursive state
$(a, k_0 a / k_1)$ is a steady state. The flux parameter $k_0$ is written in both steady-state
equations, and both change with it.

With one state, the stoichiometry matrix $S = (1, -1)$ and the flux functions $G_0 = 0$ and
$G_1 = x_1$, the flux parameter $k_0$ is written in one term, while the steady-state equation does
not change with $k_0$.
-/

namespace DomainsTest.Biology.Dynamics.SteadyStateGraphs

open Domains.Biology.Dynamics.SteadyStateGraphs Finset Matrix

/-! ### A linear chain -/

/-- The stoichiometry of $\varnothing \to x_1 \to x_2 \to \varnothing$. -/
private def chainS : Matrix (Fin 2) (Fin 3) ℝ := !![1, -1, 0; 0, 1, -1]

/-- The flux functions $1$, $x_1$ and $x_2$ of the chain. -/
private def chainG : Fin 3 → (Fin 2 → ℝ) → Unit → ℝ :=
  ![fun _ _ => 1, fun x _ => x 0, fun x _ => x 1]

private theorem chain_field (k : Fin 3 → ℝ) (x : Fin 2 → ℝ) :
    fluxField chainS k chainG () x 0 = k 0 - x 0 * k 1 ∧
      fluxField chainS k chainG () x 1 = k 1 * x 0 - x 1 * k 2 := by
  simp only [fluxField_apply, chainS, chainG, Fin.sum_univ_three]
  constructor <;> simp <;> ring

/-- The steady-state form of the chain: $x_1 = k_0/k_1$ with no heads and
$x_2 = k_1 x_1 / k_2$ with the head $x_1$. -/
private def chainForm (k : Fin 3 → ℝ) (h0 : 0 ≤ k 0) (h1 : 0 < k 1) (h2 : 0 < k 2) :
    SteadyStateForm (fluxField chainS k chainG ()) where
  inFlux := ![fun _ => k 0, fun x => k 1 * x 0]
  outRate := ![fun _ => k 1, fun _ => k 2]
  heads := ![∅, {0}]
  field_eq x _ i := by
    fin_cases i
    · simpa using (chain_field k x).1
    · simpa using (chain_field k x).2
  inFlux_nonneg x hx i := by
    fin_cases i
    · simpa using h0
    · simpa using mul_nonneg h1.le (hx 0)
  outRate_pos x _ i := by
    fin_cases i
    · simpa using h1
    · simpa using h2
  inFlux_congr i x y _ _ hxy := by
    fin_cases i
    · rfl
    · simp [hxy 0 (by simp)]
  outRate_congr i x y _ _ _ := by
    fin_cases i <;> rfl

private theorem chain_acyclic (k : Fin 3 → ℝ) (h0 : 0 ≤ k 0) (h1 : 0 < k 1) (h2 : 0 < k 2) :
    (chainForm k h0 h1 h2).graph.IsAcyclic := by
  refine Digraph.isAcyclic_iff_wellFounded.mpr
    (Subrelation.wf (r := fun j i : Fin 2 => (j : ℕ) < i) ?_ (measure fun i : Fin 2 => (i : ℕ)).wf)
  intro j i hji
  change j ∈ ![(∅ : Set (Fin 2)), {0}] i at hji
  fin_cases i <;> fin_cases j <;> simp_all

/-- For $k_0 \ge 0$ and $k_1, k_2 > 0$, the recursive steady state of the chain is
$(k_0/k_1, k_0/k_2)$, and it is a zero of the vector field. -/
example (k : Fin 3 → ℝ) (h0 : 0 ≤ k 0) (h1 : 0 < k 1) (h2 : 0 < k 2) :
    (chainForm k h0 h1 h2).steadyState (chain_acyclic k h0 h1 h2) = ![k 0 / k 1, k 0 / k 2] ∧
      fluxField chainS k chainG () ![k 0 / k 1, k 0 / k 2] = 0 := by
  obtain ⟨-, heq, hzero⟩ := (chainForm k h0 h1 h2).steadyState_spec (chain_acyclic k h0 h1 h2)
  set xs := (chainForm k h0 h1 h2).steadyState (chain_acyclic k h0 h1 h2)
  have e0 : xs 0 = k 0 / k 1 := heq 0
  have e1 : xs 1 = k 1 * xs 0 / k 2 := heq 1
  have hval : xs = ![k 0 / k 1, k 0 / k 2] := by
    funext i
    fin_cases i
    · simpa using e0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [e1, e0]
      field_simp
  exact ⟨hval, hval ▸ hzero⟩

/-- For $k_0 \ge 0$ and $k_1, k_2 > 0$: from a nonnegative value $a$ of the head $x_1$, the value
$k_1 a / k_2$ of $x_2$ is nonnegative and solves the second steady-state equation. -/
example (k : Fin 3 → ℝ) (h0 : 0 ≤ k 0) (h1 : 0 < k 1) (h2 : 0 < k 2) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    0 ≤ k 1 * a / k 2 ∧ fluxField chainS k chainG () ![a, k 1 * a / k 2] 1 = 0 := by
  have hx : (0 : Fin 2 → ℝ) ≤ ![a, b] := by
    intro j
    fin_cases j
    · simpa using ha
    · simpa using hb
  obtain ⟨hv, -, hsolve, -⟩ := (chainForm k h0 h1 h2).headValue_spec hx 1
  obtain ⟨-, hzero⟩ := hsolve (by simp [chainForm])
  have hupd : Function.update ![a, b] 1 (k 1 * a / k 2) = ![a, k 1 * a / k 2] := by
    funext j
    fin_cases j <;> simp
  simp only [chainForm, Matrix.cons_val_one, Matrix.cons_val_zero] at hv hzero
  exact ⟨hv, hupd ▸ hzero⟩

/-! ### A two-cycle -/

/-- The stoichiometry of $x_1 \rightleftharpoons x_2$. -/
private def cycS : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

/-- The flux functions $x_1$ and $x_2$ of the reversible conversion. -/
private def cycG : Fin 2 → (Fin 2 → ℝ) → Unit → ℝ := ![fun x _ => x 0, fun x _ => x 1]

private theorem cyc_field (k : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    fluxField cycS k cycG () x 0 = k 1 * x 1 - x 0 * k 0 ∧
      fluxField cycS k cycG () x 1 = k 0 * x 0 - x 1 * k 1 := by
  simp only [fluxField_apply, cycS, cycG, Fin.sum_univ_two]
  constructor <;> simp <;> ring

/-- The steady-state form of the reversible conversion: $x_1 = k_1 x_2 / k_0$ and
$x_2 = k_0 x_1 / k_1$, each the head of the other. -/
private def cycForm (k : Fin 2 → ℝ) (h0 : 0 < k 0) (h1 : 0 < k 1) :
    SteadyStateForm (fluxField cycS k cycG ()) where
  inFlux := ![fun x => k 1 * x 1, fun x => k 0 * x 0]
  outRate := ![fun _ => k 0, fun _ => k 1]
  heads := ![{1}, {0}]
  field_eq x _ i := by
    fin_cases i
    · simpa using (cyc_field k x).1
    · simpa using (cyc_field k x).2
  inFlux_nonneg x hx i := by
    fin_cases i
    · simpa using mul_nonneg h1.le (hx 1)
    · simpa using mul_nonneg h0.le (hx 0)
  outRate_pos x _ i := by
    fin_cases i
    · simpa using h0
    · simpa using h1
  inFlux_congr i x y _ _ hxy := by
    fin_cases i
    · simp [hxy 1 (by simp)]
    · simp [hxy 0 (by simp)]
  outRate_congr i x y _ _ _ := by
    fin_cases i <;> rfl

/-- For $k_0, k_1 > 0$, the steady-state graph of the reversible conversion has the cycle
$x_1 \to x_2 \to x_1$. -/
example (k : Fin 2 → ℝ) (h0 : 0 < k 0) (h1 : 0 < k 1) : ¬ (cycForm k h0 h1).graph.IsAcyclic := by
  intro h
  have e01 : (cycForm k h0 h1).graph.Adj 0 1 := by simp [SteadyStateForm.graph, cycForm]
  have e10 : (cycForm k h0 h1).graph.Adj 1 0 := by simp [SteadyStateForm.graph, cycForm]
  exact h 0 (Relation.TransGen.tail (Relation.TransGen.single e01) e10)

private theorem cyc_acyclic_without (k : Fin 2 → ℝ) (h0 : 0 < k 0) (h1 : 0 < k 1) :
    ((cycForm k h0 h1).graphWithout {0}).IsAcyclic := by
  refine Digraph.isAcyclic_iff_wellFounded.mpr
    (Subrelation.wf (r := fun j i : Fin 2 => (j : ℕ) < i) ?_ (measure fun i : Fin 2 => (i : ℕ)).wf)
  rintro j i ⟨hj, hi, hj0⟩
  change j ∈ ![({1} : Set (Fin 2)), {0}] i at hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- For $k_0, k_1 > 0$ and $a \ge 0$, taking $x_1$ as a free parameter with value $a$ and removing
its edges, the recursive state is $(a, k_0 a / k_1)$, and it is a steady state. -/
example (k : Fin 2 → ℝ) (h0 : 0 < k 0) (h1 : 0 < k 1) (a : ℝ) (ha : 0 ≤ a) :
    (cycForm k h0 h1).steadyStateWith {0} (fun _ => a) (cyc_acyclic_without k h0 h1) =
        ![a, k 0 * a / k 1] ∧
      fluxField cycS k cycG () ![a, k 0 * a / k 1] = 0 := by
  obtain ⟨-, hval, heq, hf⟩ := (cycForm k h0 h1).steadyStateWith_spec (P := {0})
    (a := fun _ => a) (fun _ _ => ha) (cyc_acyclic_without k h0 h1)
  set xs := (cycForm k h0 h1).steadyStateWith {0} (fun _ => a) (cyc_acyclic_without k h0 h1)
  have e0 : xs 0 = a := hval 0 (Set.mem_singleton 0)
  have e1 : xs 1 = k 0 * xs 0 / k 1 := heq 1 (by simp)
  have hv : xs = ![a, k 0 * a / k 1] := by
    funext i
    fin_cases i
    · simpa using e0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [e1, e0]
  refine ⟨hv, ?_⟩
  rw [← hv]
  refine fluxField_eq_zero_of_vecMul_eq_zero (w := ![1, 1]) (c := 0) ?_ (by simp) k cycG () xs ?_
  · funext l
    fin_cases l <;> simp [cycS, vecMul, dotProduct, Fin.sum_univ_two]
  · intro i hi
    exact hf i (by simpa using hi)

/-- The conserved total $x_1 + x_2$ makes the second steady-state equation follow from the
first. -/
example (k : Fin 2 → ℝ) (x : Fin 2 → ℝ) (h : fluxField cycS k cycG () x 0 = 0) :
    fluxField cycS k cycG () x = 0 := by
  refine fluxField_eq_zero_of_vecMul_eq_zero (w := ![1, 1]) (c := 1) ?_ (by simp) k cycG () x ?_
  · funext l
    fin_cases l <;> simp [cycS, vecMul, dotProduct, Fin.sum_univ_two]
  · intro i hi
    fin_cases i
    · exact h
    · exact absurd rfl hi

/-- For $x_1 \ne 0$, the first steady-state equation holds exactly when $k_0 = k_1 x_2 / x_1$. -/
example (k : Fin 2 → ℝ) (x : Fin 2 → ℝ) (hx : x 0 ≠ 0) :
    fluxField cycS k cycG () x 0 = 0 ↔ k 0 = k 1 * x 1 / x 0 := by
  rw [fluxField_apply_eq_zero_iff (l := 0) (by simpa [cycS, cycG] using hx)]
  have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase, Finset.sum_singleton]
  simp only [cycS, cycG, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor <;> intro h <;> rw [h] <;> field_simp

/-- For nonnegative $k$ and $x$, the expression $k_1 x_2 / x_1$, with $1/0$ read as $0$, for the
out-flux parameter $k_0$ in the first steady-state equation is nonnegative. -/
example (k : Fin 2 → ℝ) (x : Fin 2 → ℝ) (hk : ∀ j, 0 ≤ k j) (hx : 0 ≤ x) :
    0 ≤ -(1 / (cycS 0 0 * cycG 0 x ())) * ∑ j ∈ univ.erase 0, cycS 0 j * k j * cycG j x () := by
  have hG : ∀ j, 0 ≤ cycG j x () := by
    intro j
    fin_cases j
    · simpa [cycG] using hx 0
    · simpa [cycG] using hx 1
  have hout : #{j | cycS 0 j < 0} = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext j
    fin_cases j <;> simp [cycS]
  exact (exists_onlySign_and_split_nonneg hk hG).2 0 (Or.inr ⟨by simp [cycS], hout⟩)

/-- The flux parameter $k_0$ is written in both steady-state equations. -/
example : #{p ∈ writtenTerms cycS | p.2 = 0} = 2 := by
  rw [(mem_writtenTerms_iff_and_card cycS 0).2]
  have hall : ({i | cycS i 0 ≠ 0} : Finset (Fin 2)) = univ := by
    ext i
    fin_cases i <;> simp [cycS]
  rw [hall, Finset.card_univ, Fintype.card_fin]

open Classical in
/-- Both steady-state equations change with the flux parameter $k_0$. -/
example : #{i | FluxParamOccurs cycS cycG () i 0} = 2 := by
  have hG : ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ cycG 0 x () ≠ 0 := by
    refine ⟨![1, 0], ?_, by simp [cycG]⟩
    intro j
    fin_cases j <;> simp
  rw [(fluxParamOccurs_iff_and_card cycS cycG () 0 hG).2]
  have hall : ({i | cycS i 0 ≠ 0} : Finset (Fin 2)) = univ := by
    ext i
    fin_cases i <;> simp [cycS]
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-! ### A written flux parameter with a zero flux function -/

/-- The stoichiometry $S = (1, -1)$ of one state $x_1$ with one in-flux and one out-flux. -/
private def zeroS : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ => ![1, -1]

/-- The flux functions $G_0 = 0$ and $G_1 = x_1$. -/
private def zeroG : Fin 2 → (Fin 1 → ℝ) → Unit → ℝ := ![fun _ _ => 0, fun x _ => x 0]

/-- The flux parameter $k_0$ is written in one term of the steady-state equations, while the
steady-state equation does not change with $k_0$. -/
example : #{p ∈ writtenTerms zeroS | p.2 = 0} = 1 ∧ ∀ i, ¬ FluxParamOccurs zeroS zeroG () i 0 := by
  refine ⟨?_, ?_⟩
  · rw [(mem_writtenTerms_iff_and_card zeroS 0).2]
    have hall : ({i | zeroS i 0 ≠ 0} : Finset (Fin 1)) = univ := by
      ext i
      fin_cases i
      simp [zeroS]
    rw [hall, Finset.card_univ, Fintype.card_fin]
  · rintro i ⟨x, -, k, k', hk, hne⟩
    apply hne
    simp [fluxField_apply, zeroS, zeroG, Fin.sum_univ_two, hk 1 (by decide)]

end DomainsTest.Biology.Dynamics.SteadyStateGraphs
