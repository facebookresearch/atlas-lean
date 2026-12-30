/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SISPhasePortrait

/-!
# Tests for the invariant lines and finite equilibria of the SIS model

The model $b = c = m = 1$, $k = 3$ has $bk = 3 > m + c = 2$: its equilibria are $q = (3, 0)$
and $p = (2, 1)$, with $p$ a node and $q$ a saddle, and the constant curve at $q$ is an integral
curve, which keeps the invariant lines through $q$. The model $b = c = 1$, $m = 2$, $k = 2$ has
$m > bk - c$, so $p = (3, -1)$ is a saddle and $q = (2, 0)$ a node; the model $b = 1$, $c = 0$,
$m = -1$, $k = 2$ is a case with $m < 0$; and $b = c = m = 1$, $k = 2$ has $m = bk - c$, where
$p = q$.
-/

open Set Domains.Biology.Epidemiology.SISPhasePortrait MathlibExt.Biology.Dynamics.PlanarStability

/-! ### Equilibria -/

example : field 1 1 1 3 ![2, 1] = 0 :=
  ((equilibria (b := 1) (c := 1) (m := 1) (k := 3) one_ne_zero one_ne_zero).1 _).2
    (Or.inr (by norm_num))

example : field 1 1 1 3 ![3, 0] = 0 :=
  ((equilibria (b := 1) (c := 1) (m := 1) (k := 3) one_ne_zero one_ne_zero).1 _).2 (Or.inl rfl)

/-- The point $(0, 0)$ is not an equilibrium when $m k \ne 0$. -/
example : field 1 1 1 3 ![0, 0] ≠ 0 := by
  intro h
  rcases ((equilibria (b := 1) (c := 1) (m := 1) (k := 3) one_ne_zero one_ne_zero).1 _).1 h
    with h | h
  · have := congrFun h 0
    norm_num at this
  · have := congrFun h 0
    norm_num at this

/-- For $b = c = m = 1$, $k = 3$ the endemic state has positive infected part. -/
example : 0 < (3 : ℝ) - (1 + 1) / 1 := by
  rw [(equilibria (b := 1) (c := 1) (m := 1) (k := 3) one_ne_zero one_ne_zero).2.1,
    (equilibria (b := 1) (c := 1) (m := 1) (k := 3) one_ne_zero one_ne_zero).2.2]
  norm_num

/-! ### Invariant lines -/

/-- The constant curve at $q = (3, 0)$ is an integral curve of the field. -/
theorem isIntegralCurveOn_const :
    IsIntegralCurveOn (fun _ : ℝ => (![3, 0] : Fin 2 → ℝ)) (fun _ => field 1 1 1 3) univ := by
  intro t _
  have hq : field 1 1 1 3 ![3, 0] = 0 :=
    ((equilibria (b := 1) (c := 1) (m := 1) (k := 3) one_ne_zero one_ne_zero).1 _).2
      (Or.inl rfl)
  dsimp only
  rw [hq]
  exact hasDerivWithinAt_const _ _ _

/-- The invariant lines through $q$ apply to the constant curve at $q$. -/
example (t : ℝ) : (fun _ : ℝ => (![3, 0] : Fin 2 → ℝ)) t 1 = 0 :=
  (invariant_lines ordConnected_univ isIntegralCurveOn_const (mem_univ 0)).1 (by simp) t
    (mem_univ t)

/-- Every integral curve on all times that starts on the line $x + y = 3$ stays on it. -/
example {γ : ℝ → Fin 2 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ => field 1 1 1 3) univ)
    (h : γ 0 0 + γ 0 1 = 3) : γ (-5) 0 + γ (-5) 1 = 3 :=
  (invariant_lines ordConnected_univ hγ (mem_univ 0)).2.1 h _ (mem_univ _)

/-- With $c = bk$, every integral curve on $[0, 1]$ that starts on the line $x = k$ stays on it. -/
example {γ : ℝ → Fin 2 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ => field 1 3 1 3) (Icc 0 1))
    (h : γ 0 0 = 3) : γ 1 0 = 3 :=
  (invariant_lines ordConnected_Icc hγ ⟨le_rfl, zero_le_one⟩).2.2 (by norm_num) h 1
    ⟨zero_le_one, le_rfl⟩

/-! ### Saddles and nodes -/

/-- For $b = c = m = 1$, $k = 3$: $p = (2, 1)$ is a node and $q = (3, 0)$ a saddle. -/
example : (linearType (jacobian 1 1 1 ![2, 1]).trace (jacobian 1 1 1 ![2, 1]).det = .stableNode ∨
      linearType (jacobian 1 1 1 ![2, 1]).trace (jacobian 1 1 1 ![2, 1]).det = .unstableNode) ∧
    linearType (jacobian 1 1 1 ![3, 0]).trace (jacobian 1 1 1 ![3, 0]).det = .saddle := by
  have h := (saddle_node (b := 1) (c := 1) (m := 1) (k := 3) one_ne_zero).2.1
    (Or.inl ⟨by norm_num, by norm_num⟩)
  have hp : (![(1 + 1) / 1, 3 - (1 + 1) / 1] : Fin 2 → ℝ) = ![2, 1] := by norm_num
  simpa only [hp] using h

/-- The same model through the threshold: $bk > m + c$. -/
example : (linearType (jacobian 1 1 1 ![2, 1]).trace (jacobian 1 1 1 ![2, 1]).det = .stableNode ∨
      linearType (jacobian 1 1 1 ![2, 1]).trace (jacobian 1 1 1 ![2, 1]).det = .unstableNode) ∧
    linearType (jacobian 1 1 1 ![3, 0]).trace (jacobian 1 1 1 ![3, 0]).det = .saddle := by
  have h := ((saddle_node (b := 1) (c := 1) (m := 1) (k := 3) one_ne_zero).2.2.1 one_pos).1
    (by norm_num)
  have hp : (![(1 + 1) / 1, 3 - (1 + 1) / 1] : Fin 2 → ℝ) = ![2, 1] := by norm_num
  simpa only [hp] using h

/-- For $b = c = 1$, $m = 2$, $k = 2$: $p = (3, -1)$ is a saddle and $q = (2, 0)$ a node. -/
example : linearType (jacobian 1 1 2 ![3, -1]).trace (jacobian 1 1 2 ![3, -1]).det = .saddle ∧
    (linearType (jacobian 1 1 2 ![2, 0]).trace (jacobian 1 1 2 ![2, 0]).det = .stableNode ∨
      linearType (jacobian 1 1 2 ![2, 0]).trace (jacobian 1 1 2 ![2, 0]).det = .unstableNode) := by
  have h := (saddle_node (b := 1) (c := 1) (m := 2) (k := 2) one_ne_zero).1
    (Or.inl ⟨by norm_num, by norm_num⟩)
  have hp : (![(2 + 1) / 1, 2 - (2 + 1) / 1] : Fin 2 → ℝ) = ![3, -1] := by norm_num
  simpa only [hp] using h

/-- A case with $m < 0$: for $b = 1$, $c = 0$, $m = -1$, $k = 2$, $p = (-1, 3)$ is a saddle. -/
example : linearType (jacobian 1 0 (-1) ![-1, 3]).trace
    (jacobian 1 0 (-1) ![-1, 3]).det = .saddle := by
  have h := ((saddle_node (b := 1) (c := 0) (m := -1) (k := 2) one_ne_zero).1
    (Or.inr ⟨by norm_num, by norm_num⟩)).1
  have hp : (![(-1 + 0) / 1, 2 - (-1 + 0) / 1] : Fin 2 → ℝ) = ![-1, 3] := by norm_num
  simpa only [hp] using h

/-- For $b = c = m = 1$, $k = 2$, $m = bk - c$ and the two equilibria coincide. -/
example : (![(1 + 1) / 1, 2 - (1 + 1) / 1] : Fin 2 → ℝ) = ![2, 0] :=
  (saddle_node (b := 1) (c := 1) (m := 1) (k := 2) one_ne_zero).2.2.2.2 (by norm_num)

/-! ### The Jacobian matrix -/

example : HasFDerivAt (field 1 1 1 3)
    (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian 1 1 1 ![2, 1]))) ![2, 1] :=
  hasFDerivAt_field 1 1 1 3 _
