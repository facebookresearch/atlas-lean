/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Finite hidden-action agency

A principal commits to a wage schedule on outcomes, not on actions. A risk-neutral agent
chooses an action after seeing that schedule. A best response maximizes the agent's utility;
selection among best responses in favor of the principal is a separate predicate. Under limited
liability a zero-cost alternative guarantees participation of a best response at outside utility
zero, but need not do so at a positive outside utility.

Source: Dütting, Feldman and Talgam-Cohen, *Algorithmic Contract Theory: A Survey*, §2;
Dütting, Roughgarden and Talgam-Cohen, *Simple versus Optimal Contracts*, §2.
-/

@[expose] public section

namespace Domains.Economics.HiddenAction

open Convexity MathlibExt.Economics.ExpectedUtility

/-- A hidden-action technology with nonnegative costs, an outcome reward, and a finitely supported
outcome law for each action. The structure does not require either type to be finite. The expected
payment API below assumes a finite outcome type. -/
structure Model (A O : Type*) where
  /-- Conditional law of the observable outcome for each hidden action. -/
  law : A → StdSimplex ℝ O
  /-- Disutility of each action in monetary units. -/
  cost : A → ℝ
  /-- Effort disutility is nonnegative. -/
  cost_nonneg : ∀ a, 0 ≤ cost a
  /-- Gross monetary return to the principal in each observable outcome. -/
  reward : O → ℝ

namespace Model

variable {A O : Type*} [Fintype O] (M : Model A O)

/-- Expected wage conditional on the action, not a wage conditional on effort. -/
noncomputable def payment (w : O → ℝ) (a : A) : ℝ := expectedUtility w (M.law a)

/-- The risk-neutral agent's expected wage net of effort cost. -/
noncomputable def agentUtility (w : O → ℝ) (a : A) : ℝ := M.payment w a - M.cost a

/-- Expected gross reward net of the expected wage. -/
noncomputable def profit (w : O → ℝ) (a : A) : ℝ := M.payment M.reward a - M.payment w a

/-- Limited liability means that no realized wage is negative, including off-path outcomes. -/
def LimitedLiability (w : O → ℝ) : Prop := ∀ o, 0 ≤ w o

/-- The agent participates when expected wages minus effort cost reach its outside utility. -/
def Participates (outside : ℝ) (w : O → ℝ) (a : A) : Prop := outside ≤ M.agentUtility w a

/-- An action is a weak best response if no alternative gives the agent higher net utility. -/
def BestResponse (w : O → ℝ) (a : A) : Prop := ∀ j, M.agentUtility w j ≤ M.agentUtility w a

/-- A favorable selection maximizes principal profit on the agent's best-response set. -/
def Selected (w : O → ℝ) (a : A) : Prop :=
  M.BestResponse w a ∧ ∀ j, M.BestResponse w j → M.profit w j ≤ M.profit w a

/-- All distinct deviations are strictly worse for the agent. -/
def StrictlyImplements (w : O → ℝ) (a : A) : Prop :=
  ∀ j, j ≠ a → M.agentUtility w j < M.agentUtility w a

/-- Principal profit plus agent utility equals expected gross reward minus the action's cost. -/
theorem profit_add_agentUtility (w : O → ℝ) (a : A) :
    M.profit w a + M.agentUtility w a = M.payment M.reward a - M.cost a := by
  unfold profit agentUtility
  linarith

/-- If the agent participates, principal profit is at most the expected gross reward minus the
action's cost and the agent's outside utility. -/
theorem profit_le_observable {outside : ℝ} {w : O → ℝ} {a : A}
    (h : M.Participates outside w a) :
    M.profit w a ≤ M.payment M.reward a - M.cost a - outside := by
  unfold Participates at h
  linarith [M.profit_add_agentUtility w a]

/-- A constant wage of `k` has expected payment `k` under every action law. -/
theorem payment_const (k : ℝ) (a : A) : M.payment (fun _ => k) a = k := by
  unfold payment expectedUtility
  rw [← Finset.sum_mul, (M.law a).total_of_fintype, one_mul]

/-- For a verifiable action `a` and nonnegative outside utility, some limited-liability wage gives
the agent exactly that outside utility and the principal the expected gross reward minus action
cost and outside utility. The action need not be a best response to that wage. -/
theorem observable_attains (a : A) {outside : ℝ} (ho : 0 ≤ outside) :
    ∃ w : O → ℝ, LimitedLiability w ∧ M.agentUtility w a = outside ∧
      M.profit w a = M.payment M.reward a - M.cost a - outside := by
  refine ⟨fun _ => M.cost a + outside, fun _ => add_nonneg (M.cost_nonneg a) ho, ?_, ?_⟩
  · rw [agentUtility, M.payment_const]
    linarith
  · rw [profit, M.payment_const]
    linarith

/-- Expected payment is nonnegative under limited liability. -/
theorem payment_nonneg {w : O → ℝ} (hw : LimitedLiability w) (a : A) : 0 ≤ M.payment w a :=
  Finset.sum_nonneg fun o _ => mul_nonneg ((M.law a).nonneg o) (hw o)

/-- Under limited liability, if a zero-cost action exists, every best response participates at
reservation utility zero. -/
theorem participates_of_zero_cost {w : O → ℝ} {a z : A} (hw : LimitedLiability w)
    (hz : M.cost z = 0) (ha : M.BestResponse w a) : M.Participates 0 w a := by
  have hz' : 0 ≤ M.agentUtility w z := by simpa [agentUtility, hz] using M.payment_nonneg hw z
  exact hz'.trans (ha z)

/-- Action `a` is a best response if and only if, for every alternative `j`, the expected wage
at `a` minus that at `j` is at least the cost of `a` minus the cost of `j`. -/
theorem bestResponse_iff (w : O → ℝ) (a : A) : M.BestResponse w a ↔
    ∀ j, M.cost a - M.cost j ≤ M.payment w a - M.payment w j := by
  constructor <;> intro h j <;> have hj := h j <;> unfold agentUtility at * <;> linarith

/-- If `a` is a best response to `w` and `b` to `v`, the change in expected wage from `v` to `w`
is at least as large at `a` as at `b`. Either change may be negative; no tie rule is required. -/
theorem revealed_payment_difference {w v : O → ℝ} {a b : A}
    (ha : M.BestResponse w a) (hb : M.BestResponse v b) :
    M.payment w b - M.payment v b ≤ M.payment w a - M.payment v a := by
  have h := ha b
  have h' := hb a
  unfold agentUtility at h h'
  linarith

/-- Every contract admits a principal-favorable best response on a nonempty finite action set. -/
theorem exists_selected [Finite A] [Nonempty A] (w : O → ℝ) : ∃ a, M.Selected w a := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨a, _, h⟩ := Finset.exists_max_image Finset.univ (M.agentUtility w) Finset.univ_nonempty
  let B := Finset.univ.filter (M.BestResponse w)
  have mem (j : A) : j ∈ B ↔ M.BestResponse w j := by simp [B]
  have ha : a ∈ B := (mem a).2 fun j => h j (Finset.mem_univ j)
  obtain ⟨b, hb, hm⟩ := Finset.exists_max_image B (M.profit w) ⟨a, ha⟩
  exact ⟨b, (mem b).1 hb, fun j hj => hm j ((mem j).2 hj)⟩

/-- Strict IC identifies the only best response; it therefore survives every tie rule. -/
theorem eq_of_strict_of_bestResponse {w : O → ℝ} {a j : A} (ha : M.StrictlyImplements w a)
    (hj : M.BestResponse w j) : j = a := by
  by_contra h
  exact (ha j h).not_ge (hj a)

/-- Strict implementation implies favorable selection without requiring any tie convention. -/
theorem selected_of_strict {w : O → ℝ} {a : A} (h : M.StrictlyImplements w a) :
    M.Selected w a := by
  constructor
  · intro j
    by_cases hj : j = a
    · simp [hj]
    · exact (h j hj).le
  · intro j hj
    rw [M.eq_of_strict_of_bestResponse h hj]

end Model
end Domains.Economics.HiddenAction
