/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.BoundsConsistency
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Tests for bounds and range consistency

For the constraint $x_0 = x_1$ with domains $\{0, 1, 2\}$ and $\{0, 2\}$, the value $1$ of $x_0$ has
an interval support, since $1$ lies between the bounds of the second domain, but no domain support;
the constraint is range consistent there, and no longer when the values $1$ and $2$ are exchanged,
which changes their order. For one variable with domain $\{0, 1, 2\}$: the constraint $x_0 \ne 1$ is
bounds consistent and not range consistent, so enforcing range consistency removes the interior
value $1$ that bounds consistency keeps; and the constraint $x_0 \ne 2$ is not bounds consistent,
although it is $x_0 \ne 1$ after exchanging the values $1$ and $2$, which changes their order. For
six pairwise different variables in the intervals $[3, 4]$, $[2, 4]$, $[3, 4]$, $[2, 5]$, $[3, 6]$,
$[1, 6]$, bounds consistency reduces the domains to $[3, 4]$, $\{2\}$, $[3, 4]$, $\{5\}$, $\{6\}$,
$\{1\}$: the reduced domains lie in the intervals and are bounds consistent, and every bounds
consistent family of nonempty domains in the intervals lies in them. A general example assumes
generalized arc consistency and derives bounds consistency.
-/

@[expose] public section

open Cslib.Algorithms.Lean.ArcConsistency

namespace CSLibExtTest.Algorithms.Lean.CSP.BoundsConsistency

/-- With zero-based indices, the domains are $D_0=\{0,1,2\}$ and $D_1=\{0,2\}$. -/
def doms : Fin 2 → Finset ℕ := ![{0, 1, 2}, {0, 2}]

/-- Both domains are nonempty. -/
theorem doms_nonempty : ∀ k, (doms k).Nonempty := by decide

/-- The value $1$ of the first variable has an interval support for $x_0 = x_1$. -/
example : HasIntervalSupport (fun t => t 0 = t 1) doms doms_nonempty 0 1 := by
  refine ⟨![1, 1], fun j => ?_, rfl, rfl⟩
  fin_cases j <;> decide

/-- The value $1$ of the first variable has no domain support for $x_0 = x_1$. -/
example : ¬ HasSupport (fun t : Fin 2 → ℕ => t 0 = t 1) doms 0 1 := by
  rintro ⟨t, ht, hC, h0⟩
  have h1 := ht 1
  rw [← hC, h0] at h1
  exact absurd h1 (by decide)

/-- The constraint $x_0 = x_1$ is range consistent on these domains. -/
example : IsRangeConsistent (fun t : Fin 2 → ℕ => t 0 = t 1) doms doms_nonempty := by
  have h : ∀ m, ∀ v ∈ doms m, ∀ j, v ∈ hull doms doms_nonempty j := by decide
  exact fun m v hv => ⟨fun _ => v, h m v hv, rfl, rfl⟩

/-- The domains after exchanging the values $1$ and $2$: $\{0, 1, 2\}$ and $\{0, 1\}$. -/
def domsExchanged : Fin 2 → Finset ℕ := ![{0, 1, 2}, {0, 1}]

/-- Both exchanged domains are nonempty. -/
theorem domsExchanged_nonempty : ∀ k, (domsExchanged k).Nonempty := by decide

/-- The constraint $x_0 = x_1$, which the exchange of the values does not change, is not range
consistent on the exchanged domains: the value $2$ of $x_0$ lies above the bounds of the second
domain. So range consistency depends on the order of the values. -/
example : ¬ IsRangeConsistent (fun t : Fin 2 → ℕ => t 0 = t 1) domsExchanged
    domsExchanged_nonempty := by
  intro h
  obtain ⟨t, ht, hC, h0⟩ := h 0 2 (by decide)
  have h1 := ht 1
  rw [← hC, h0] at h1
  exact absurd h1 (by decide)

/-- Generalized arc consistency implies bounds consistency, for any constraint. -/
example (C : (Fin 2 → ℕ) → Prop) (h : IsGAC C doms) : IsBoundsConsistent C doms doms_nonempty :=
  h.isRangeConsistent.isBoundsConsistent

/-- One variable with domain $\{0, 1, 2\}$. -/
def dom3 : Fin 1 → Finset ℕ := fun _ => {0, 1, 2}

/-- The domain is nonempty. -/
theorem dom3_nonempty : ∀ k, (dom3 k).Nonempty := fun _ => ⟨0, by simp [dom3]⟩

-- The bounds of the domain are `0` and `2`.
private theorem dom3_min (k : Fin 1) : (dom3 k).min' (dom3_nonempty k) = 0 := by
  fin_cases k; decide
private theorem dom3_max (k : Fin 1) : (dom3 k).max' (dom3_nonempty k) = 2 := by
  fin_cases k; decide

/-- The constraint $x_0 \ne 1$ is bounds consistent, and its interior value $1$ has no interval
support: enforcing range consistency removes it, bounds consistency keeps it. -/
example : IsBoundsConsistent (fun t : Fin 1 → ℕ => t 0 ≠ 1) dom3 dom3_nonempty ∧
    ¬ IsRangeConsistent (fun t : Fin 1 → ℕ => t 0 ≠ 1) dom3 dom3_nonempty := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · rw [dom3_min, dom3_max]
    refine ⟨⟨fun _ => 0, fun j => ?_, by decide, rfl⟩, ⟨fun _ => 2, fun j => ?_, by decide, rfl⟩⟩
    · simp [hull, dom3_min, dom3_max]
    · simp [hull, dom3_min, dom3_max]
  · obtain ⟨t, -, hC, ht⟩ := h 0 1 (by decide)
    exact hC ht

/-- The constraint $x_0 \ne 2$ is not bounds consistent, while $x_0 \ne 1$, the same constraint
after exchanging the values $1$ and $2$, is: bounds consistency depends on the order of the
values. Neither constraint is generalized arc consistent. -/
example : ¬ IsBoundsConsistent (fun t : Fin 1 → ℕ => t 0 ≠ 2) dom3 dom3_nonempty ∧
    ¬ IsGAC (fun t : Fin 1 → ℕ => t 0 ≠ 2) dom3 ∧ ¬ IsGAC (fun t : Fin 1 → ℕ => t 0 ≠ 1) dom3 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, -, hC, ht⟩ := (h 0).2
    rw [dom3_max] at ht
    exact hC ht
  · obtain ⟨t, -, hC, ht⟩ := h 0 2 (by decide)
    exact hC ht
  · obtain ⟨t, -, hC, ht⟩ := h 0 1 (by decide)
    exact hC ht

/-! ### A worked example: six pairwise different variables -/

/-- The lower ends of the given intervals, with zero-based indices. -/
def lo : Fin 6 → ℕ := ![3, 2, 3, 2, 3, 1]
/-- The upper ends of the given intervals. -/
def hi : Fin 6 → ℕ := ![4, 4, 4, 5, 6, 6]
/-- The given intervals $[3, 4]$, $[2, 4]$, $[3, 4]$, $[2, 5]$, $[3, 6]$, $[1, 6]$. -/
def boxes : Fin 6 → Finset ℕ := fun k => Finset.Icc (lo k) (hi k)
/-- The lower ends of the reduced domains. -/
def rlo : Fin 6 → ℕ := ![3, 2, 3, 5, 6, 1]
/-- The upper ends of the reduced domains. -/
def rhi : Fin 6 → ℕ := ![4, 2, 4, 5, 6, 1]
/-- The reduced domains $[3, 4]$, $\{2\}$, $[3, 4]$, $\{5\}$, $\{6\}$, $\{1\}$. -/
def reduced : Fin 6 → Finset ℕ := fun k => Finset.Icc (rlo k) (rhi k)
/-- The first solution in the given intervals. -/
def sol₁ : Fin 6 → ℕ := ![3, 2, 4, 5, 6, 1]
/-- The second solution in the given intervals. -/
def sol₂ : Fin 6 → ℕ := ![4, 2, 3, 5, 6, 1]

/-- A tuple of pairwise different values in the given intervals is one of the two solutions. -/
theorem eq_sol_of_mem {t : Fin 6 → ℕ} (ht : ∀ k, t k ∈ boxes k) (hinj : Function.Injective t) :
    t = sol₁ ∨ t = sol₂ := by
  have b : ∀ k, lo k ≤ t k ∧ t k ≤ hi k := fun k => Finset.mem_Icc.1 (ht k)
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5
  simp only [lo, hi, Matrix.cons_val] at b0 b1 b2 b3 b4 b5
  have ne : ∀ j k : Fin 6, j ≠ k → t j ≠ t k := fun j k h => hinj.ne h
  have n01 := ne 0 1 (by decide); have n02 := ne 0 2 (by decide); have n12 := ne 1 2 (by decide)
  have n03 := ne 0 3 (by decide); have n13 := ne 1 3 (by decide); have n23 := ne 2 3 (by decide)
  have n04 := ne 0 4 (by decide); have n14 := ne 1 4 (by decide); have n24 := ne 2 4 (by decide)
  have n34 := ne 3 4 (by decide); have n05 := ne 0 5 (by decide); have n15 := ne 1 5 (by decide)
  have n25 := ne 2 5 (by decide); have n35 := ne 3 5 (by decide); have n45 := ne 4 5 (by decide)
  have h1 : t 1 = 2 := by omega
  have h3 : t 3 = 5 := by omega
  have h4 : t 4 = 6 := by omega
  have h5 : t 5 = 1 := by omega
  rcases (by omega : t 0 = 3 ∧ t 2 = 4 ∨ t 0 = 4 ∧ t 2 = 3) with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · left; funext k; fin_cases k <;> simp [sol₁, h0, h1, h2, h3, h4, h5]
  · right; funext k; fin_cases k <;> simp [sol₂, h0, h1, h2, h3, h4, h5]

-- The bounds of an interval.
private theorem min'_max'_Icc {a b : ℕ} (hab : a ≤ b) (h : (Finset.Icc a b).Nonempty) :
    (Finset.Icc a b).min' h = a ∧ (Finset.Icc a b).max' h = b := by
  constructor
  · exact le_antisymm (Finset.min'_le _ _ (Finset.mem_Icc.2 ⟨le_rfl, hab⟩))
      (Finset.mem_Icc.1 (Finset.min'_mem _ h)).1
  · exact le_antisymm (Finset.mem_Icc.1 (Finset.max'_mem _ h)).2
      (Finset.le_max' _ _ (Finset.mem_Icc.2 ⟨hab, le_rfl⟩))

/-- The reduced domains are nonempty. -/
theorem reduced_nonempty : ∀ k, (reduced k).Nonempty := fun k =>
  ⟨rlo k, Finset.mem_Icc.2 ⟨le_rfl, by fin_cases k <;> decide⟩⟩

/-- The reduced domains lie in the given intervals. -/
example : ∀ k, reduced k ⊆ boxes k := by
  have h : ∀ k, lo k ≤ rlo k ∧ rhi k ≤ hi k := by decide
  exact fun k => Finset.Icc_subset_Icc (h k).1 (h k).2

/-- The reduced domains are bounds consistent for pairwise different values. -/
example : IsBoundsConsistent (fun t : Fin 6 → ℕ => Function.Injective t) reduced
    reduced_nonempty := by
  have hs₁ : ∀ j, sol₁ j ∈ hull reduced reduced_nonempty j := fun j =>
    subset_hull j (by fin_cases j <;> decide)
  have hs₂ : ∀ j, sol₂ j ∈ hull reduced reduced_nonempty j := fun j =>
    subset_hull j (by fin_cases j <;> decide)
  have i₁ : Function.Injective sol₁ := by decide
  have i₂ : Function.Injective sol₂ := by decide
  intro k
  obtain ⟨hmin, hmax⟩ := min'_max'_Icc (by fin_cases k <;> decide : rlo k ≤ rhi k)
    (reduced_nonempty k)
  have hb : (rlo k = sol₁ k ∨ rlo k = sol₂ k) ∧ (rhi k = sol₁ k ∨ rhi k = sol₂ k) := by
    fin_cases k <;> decide
  change (reduced k).min' _ = rlo k at hmin
  change (reduced k).max' _ = rhi k at hmax
  rw [hmin, hmax]
  refine ⟨?_, ?_⟩
  · rcases hb.1 with h | h
    · exact ⟨sol₁, hs₁, i₁, h.symm⟩
    · exact ⟨sol₂, hs₂, i₂, h.symm⟩
  · rcases hb.2 with h | h
    · exact ⟨sol₁, hs₁, i₁, h.symm⟩
    · exact ⟨sol₂, hs₂, i₂, h.symm⟩

/-- Every family of nonempty domains in the given intervals that is bounds consistent for pairwise
different values lies in the reduced domains. -/
example (E : Fin 6 → Finset ℕ) (hE : ∀ k, (E k).Nonempty) (hsub : ∀ k, E k ⊆ boxes k)
    (hbc : IsBoundsConsistent (fun t : Fin 6 → ℕ => Function.Injective t) E hE) :
    ∀ k, E k ⊆ reduced k := by
  have hhull : ∀ j, hull E hE j ⊆ boxes j := by
    intro j x hx
    rw [hull, Finset.mem_Icc] at hx
    have h1 := Finset.mem_Icc.1 (hsub j (Finset.min'_mem _ (hE j)))
    have h2 := Finset.mem_Icc.1 (hsub j (Finset.max'_mem _ (hE j)))
    exact Finset.mem_Icc.2 ⟨h1.1.trans hx.1, hx.2.trans h2.2⟩
  have hlo : ∀ k, rlo k ≤ sol₁ k ∧ rlo k ≤ sol₂ k := by decide
  have hhi : ∀ k, sol₁ k ≤ rhi k ∧ sol₂ k ≤ rhi k := by decide
  intro k v hv
  obtain ⟨t, ht, hinj, htk⟩ := (hbc k).1
  obtain ⟨u, hu, uinj, huk⟩ := (hbc k).2
  have h1 : rlo k ≤ (E k).min' (hE k) := by
    rw [← htk]
    rcases eq_sol_of_mem (fun j => hhull j (ht j)) hinj with rfl | rfl
    · exact (hlo k).1
    · exact (hlo k).2
  have h2 : (E k).max' (hE k) ≤ rhi k := by
    rw [← huk]
    rcases eq_sol_of_mem (fun j => hhull j (hu j)) uinj with rfl | rfl
    · exact (hhi k).1
    · exact (hhi k).2
  exact Finset.mem_Icc.2 ⟨h1.trans (Finset.min'_le _ _ hv), (Finset.le_max' _ _ hv).trans h2⟩

end CSLibExtTest.Algorithms.Lean.CSP.BoundsConsistency
