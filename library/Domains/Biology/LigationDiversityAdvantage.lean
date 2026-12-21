/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ligation advantage of compositionally diverse templates

The at-least-one-ligation probabilities on diverse and repetitive templates,
and the advantage ratio of the diverse template over the repetitive one.

This module defines the independent-site annealing/bond weight `diverseWeight`
and the shared-annealing weight `repetitiveWeight`, the at-least-one-ligation
events `diverseEvent` and `repetitiveEvent` with their probabilities
`diverseEventProb` and `repetitiveEventProb`, the closed forms
`diverseLigationProb` and `repetitiveLigationProb`, and the advantage ratio
`ligationAdvantageRatio`, and proves `ligation_diversity_advantage`: for
`N ≥ 1` and `p₁, p₂ ∈ (0, 1)`, the event probabilities equal the closed forms,
and the ratio is at least one and equals one exactly when `N = 1`.

Sources: J. Derr, M. L. Manapat, S. Rajamani, K. Leu, R. Xulvi-Brunet,
I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically plausible mechanisms
increase compositional diversity of nucleic acid sequences", Nucleic Acids
Research 40 (2012), 4711–4722, Results ("Experimental: compositional diversity
in template-directed ligation of DNA"), https://doi.org/10.1093/nar/gks065.
-/

@[expose] public section

namespace WantedExt.Biology.LigationDiversityAdvantageWanted

open scoped BigOperators

/-- Independent-site annealing/bond weight for the compositionally diverse
(high `C_k`) template: at each of the `N` distinct sites, adjacent annealing
happens independently with probability `p₁`, and then bond formation happens
independently with probability `p₂` conditional on annealing (no bond forms
without annealing). -/
def diverseWeight (N : ℕ) (p₁ p₂ : ℝ) (A B : Fin N → Bool) : ℝ :=
  (∏ i, (if A i then p₁ else 1 - p₁)) *
    ∏ i, (if A i then (if B i then p₂ else 1 - p₂) else (if B i then 0 else 1))

/-- The at-least-one-ligation event on the diverse template: some site both
anneals and forms a bond. -/
def diverseEvent (N : ℕ) : Finset ((Fin N → Bool) × (Fin N → Bool)) :=
  Finset.univ.filter (fun AB => ∃ i, AB.1 i = true ∧ AB.2 i = true)

/-- The at-least-one-ligation event probability on the diverse template. -/
def diverseEventProb (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  ∑ AB ∈ diverseEvent N, diverseWeight N p₁ p₂ AB.1 AB.2

/-- Shared-annealing weight for the repetitive (low `C_k`) template: a single
annealing event, of probability `p₁`, applies to all `N` sites at once
(all-or-none), and then each annealed site forms a bond independently with
probability `p₂` (no bond forms without annealing). -/
def repetitiveWeight (N : ℕ) (p₁ p₂ : ℝ) (A₀ : Bool) (B : Fin N → Bool) : ℝ :=
  (if A₀ then p₁ else 1 - p₁) *
    ∏ i, (if A₀ then (if B i then p₂ else 1 - p₂) else (if B i then 0 else 1))

/-- The at-least-one-ligation event on the repetitive template: shared
annealing occurs and some site forms a bond. -/
def repetitiveEvent (N : ℕ) : Finset (Bool × (Fin N → Bool)) :=
  Finset.univ.filter (fun AB => AB.1 = true ∧ ∃ i, AB.2 i = true)

/-- The at-least-one-ligation event probability on the repetitive template. -/
def repetitiveEventProb (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  ∑ AB ∈ repetitiveEvent N, repetitiveWeight N p₁ p₂ AB.1 AB.2

/-- The closed form `1 - (1 - p₁ * p₂) ^ N` (the ratio's numerator `p_high` in
Derr et al. 2012). This definition does not state that it is the
at-least-one-ligation probability `diverseEventProb` of the independent-site
model; `ligation_diversity_advantage` states that. -/
def diverseLigationProb (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  1 - (1 - p₁ * p₂) ^ N

/-- The closed form `p₁ * (1 - (1 - p₂) ^ N)` (the ratio's denominator `p_low`
in Derr et al. 2012). This definition does not state that it is the
at-least-one-ligation probability `repetitiveEventProb` of the shared-annealing
model; `ligation_diversity_advantage` states that. -/
def repetitiveLigationProb (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  p₁ * (1 - (1 - p₂) ^ N)

/-- The ligation advantage ratio `R` (the ratio `p_high / p_low` of Derr et al.
2012): `diverseLigationProb N p₁ p₂ / repetitiveLigationProb N p₁ p₂`, that is
`(1 - (1 - p₁ * p₂) ^ N) / (p₁ * (1 - (1 - p₂) ^ N))`, with Lean's convention
`x / 0 = 0`. -/
noncomputable def ligationAdvantageRatio (N : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  diverseLigationProb N p₁ p₂ / repetitiveLigationProb N p₁ p₂

/-- The per-site annealing/bond weight of the diverse model: site `i`
contributes `siteW p₁ p₂ (A i) (B i)`, and `diverseWeight` is the product of
these over all sites. -/
private def siteW (p₁ p₂ : ℝ) (a b : Bool) : ℝ :=
  (if a then p₁ else 1 - p₁) *
    (if a then (if b then p₂ else 1 - p₂) else (if b then 0 else 1))

/-- The per-site weight with a zero factor on ligation: `siteU` agrees with
`siteW` unless the site both anneals and forms a bond, in which case it is
`0`. Summing its products over all configurations counts only the
no-ligation configurations. -/
private def siteU (p₁ p₂ : ℝ) (a b : Bool) : ℝ :=
  if a = true ∧ b = true then 0 else siteW p₁ p₂ a b

/-- A single site's weights sum to `1`. -/
private theorem siteW_total (p₁ p₂ : ℝ) :
    (∑ a : Bool, ∑ b : Bool, siteW p₁ p₂ a b) = 1 := by
  rw [Fintype.sum_bool]
  simp only [Fintype.sum_bool]
  simp only [siteW]
  simp
  ring

/-- A single site's zero-factored weights sum to `1 - p₁ * p₂`. -/
private theorem siteU_total (p₁ p₂ : ℝ) :
    (∑ a : Bool, ∑ b : Bool, siteU p₁ p₂ a b) = 1 - p₁ * p₂ := by
  rw [Fintype.sum_bool]
  simp only [Fintype.sum_bool]
  simp only [siteU, siteW]
  simp
  ring

/-- A double sum of per-site products factors as a product of per-site double
sums. -/
private theorem sum_prod_factor (N : ℕ) (w : Bool → Bool → ℝ) :
    (∑ A : Fin N → Bool, ∑ B : Fin N → Bool, ∏ i, w (A i) (B i)) =
    ∏ _i : Fin N, (∑ a : Bool, ∑ b : Bool, w a b) := by
  have hinner : ∀ A : Fin N → Bool,
      (∑ B : Fin N → Bool, ∏ i, w (A i) (B i)) = ∏ i, ∑ b : Bool, w (A i) b :=
    fun A => (Fintype.prod_sum (fun i b => w (A i) b)).symm
  simp only [hinner]
  exact (Fintype.prod_sum (fun _ a => ∑ b : Bool, w a b)).symm

/-- A sum over annealing/bond pairs of per-site products factors as a product
of per-site double sums. -/
private theorem sum_pair_prod (N : ℕ) (w : Bool → Bool → ℝ) :
    (∑ AB : (Fin N → Bool) × (Fin N → Bool), ∏ i, w (AB.1 i) (AB.2 i)) =
    ∏ _i : Fin N, (∑ a : Bool, ∑ b : Bool, w a b) := by
  have hsplit : (∑ AB : (Fin N → Bool) × (Fin N → Bool), ∏ i, w (AB.1 i) (AB.2 i)) =
      (∑ A : Fin N → Bool, ∑ B : Fin N → Bool, ∏ i, w (A i) (B i)) := by
    rw [Fintype.sum_prod_type]
  rw [hsplit]
  exact sum_prod_factor N w

/-- `diverseWeight` is the product of the per-site weights `siteW`. -/
private theorem diverseWeight_eq_prod (N : ℕ) (p₁ p₂ : ℝ) (A B : Fin N → Bool) :
    diverseWeight N p₁ p₂ A B = ∏ i, siteW p₁ p₂ (A i) (B i) := by
  simp only [diverseWeight, siteW, ← Finset.prod_mul_distrib]

/-- The diverse weights sum to `1` over all configurations. -/
private theorem diverse_total (N : ℕ) (p₁ p₂ : ℝ) :
    (∑ AB : (Fin N → Bool) × (Fin N → Bool), diverseWeight N p₁ p₂ AB.1 AB.2) = 1 := by
  have h := sum_pair_prod N (siteW p₁ p₂)
  simp only [diverseWeight_eq_prod] at h ⊢
  rw [h]
  simp only [siteW_total]
  exact Finset.prod_const_one

/-- The diverse weights sum to `(1 - p₁ * p₂) ^ N` over the configurations
with no ligation. -/
private theorem diverse_compl (N : ℕ) (p₁ p₂ : ℝ) :
    (∑ AB ∈ Finset.univ.filter
      (fun AB : (Fin N → Bool) × (Fin N → Bool) => ¬ ∃ i, AB.1 i = true ∧ AB.2 i = true),
      diverseWeight N p₁ p₂ AB.1 AB.2) = (1 - p₁ * p₂) ^ N := by
  have hU : (∑ AB : (Fin N → Bool) × (Fin N → Bool), ∏ i, siteU p₁ p₂ (AB.1 i) (AB.2 i)) =
      (1 - p₁ * p₂) ^ N := by
    rw [sum_pair_prod]
    simp only [siteU_total]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool)))
    (fun AB => ∃ i, AB.1 i = true ∧ AB.2 i = true)
    (fun AB => ∏ i, siteU p₁ p₂ (AB.1 i) (AB.2 i))
  have hzero : (∑ AB ∈ Finset.univ.filter
      (fun AB : (Fin N → Bool) × (Fin N → Bool) => ∃ i, AB.1 i = true ∧ AB.2 i = true),
      ∏ i, siteU p₁ p₂ (AB.1 i) (AB.2 i)) = 0 := by
    apply Finset.sum_eq_zero
    intro AB hAB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hAB
    obtain ⟨i, hi⟩ := hAB
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [siteU]
    simp [hi]
  have hagree : (∑ AB ∈ Finset.univ.filter
      (fun AB : (Fin N → Bool) × (Fin N → Bool) => ¬ ∃ i, AB.1 i = true ∧ AB.2 i = true),
      ∏ i, siteU p₁ p₂ (AB.1 i) (AB.2 i)) =
      (∑ AB ∈ Finset.univ.filter
      (fun AB : (Fin N → Bool) × (Fin N → Bool) => ¬ ∃ i, AB.1 i = true ∧ AB.2 i = true),
      ∏ i, siteW p₁ p₂ (AB.1 i) (AB.2 i)) := by
    apply Finset.sum_congr rfl
    intro AB hAB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hAB
    apply Finset.prod_congr rfl
    intro i _
    simp only [siteU]
    have hn : ¬ (AB.1 i = true ∧ AB.2 i = true) := fun h => hAB ⟨i, h⟩
    simp [hn]
  have hW : (∑ AB ∈ Finset.univ.filter
      (fun AB : (Fin N → Bool) × (Fin N → Bool) => ¬ ∃ i, AB.1 i = true ∧ AB.2 i = true),
      diverseWeight N p₁ p₂ AB.1 AB.2) =
      (∑ AB ∈ Finset.univ.filter
      (fun AB : (Fin N → Bool) × (Fin N → Bool) => ¬ ∃ i, AB.1 i = true ∧ AB.2 i = true),
      ∏ i, siteW p₁ p₂ (AB.1 i) (AB.2 i)) := by
    apply Finset.sum_congr rfl
    intro AB _
    exact diverseWeight_eq_prod N p₁ p₂ AB.1 AB.2
  rw [hzero, zero_add] at hsplit
  rw [hW, ← hagree, hsplit, hU]

/-- The diverse at-least-one-ligation probability equals
`1 - (1 - p₁ * p₂) ^ N`: one minus the no-ligation probability. -/
private theorem diverse_closed (N : ℕ) (p₁ p₂ : ℝ) :
    diverseEventProb N p₁ p₂ = diverseLigationProb N p₁ p₂ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool)))
    (fun AB => ∃ i, AB.1 i = true ∧ AB.2 i = true)
    (fun AB => diverseWeight N p₁ p₂ AB.1 AB.2)
  have htotal := diverse_total N p₁ p₂
  have hcompl := diverse_compl N p₁ p₂
  simp only [diverseEventProb, diverseEvent, diverseLigationProb]
  linarith [hsplit, htotal, hcompl]

/-- The per-site bond weight given annealing: `p₂` on bond formation,
`1 - p₂` otherwise. -/
private def bondW (p₂ : ℝ) (b : Bool) : ℝ :=
  if b then p₂ else 1 - p₂

/-- The per-site bond weight with a zero factor on bond formation. -/
private def bondU (p₂ : ℝ) (b : Bool) : ℝ :=
  if b = true then 0 else bondW p₂ b

/-- A single annealed site's bond weights sum to `1`. -/
private theorem bondW_total (p₂ : ℝ) : (∑ b : Bool, bondW p₂ b) = 1 := by
  simp [bondW]

/-- A single annealed site's zero-factored bond weights sum to `1 - p₂`. -/
private theorem bondU_total (p₂ : ℝ) : (∑ b : Bool, bondU p₂ b) = 1 - p₂ := by
  simp [bondU, bondW]

/-- The bond-weight products sum to `1` over all bond configurations. -/
private theorem inner_total (N : ℕ) (p₂ : ℝ) :
    (∑ B : Fin N → Bool, ∏ i, bondW p₂ (B i)) = 1 := by
  have h := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) => bondW p₂ b)).symm
  rw [h]
  simp only [bondW_total]
  exact Finset.prod_const_one

/-- The bond-weight products sum to `(1 - p₂) ^ N` over the configurations
with no bond. -/
private theorem inner_compl (N : ℕ) (p₂ : ℝ) :
    (∑ B ∈ Finset.univ.filter (fun B : Fin N → Bool => ¬ ∃ i, B i = true),
      ∏ i, bondW p₂ (B i)) = (1 - p₂) ^ N := by
  have hU : (∑ B : Fin N → Bool, ∏ i, bondU p₂ (B i)) = (1 - p₂) ^ N := by
    have h := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) => bondU p₂ b)).symm
    rw [h]
    simp only [bondU_total]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin N → Bool))
    (fun B => ∃ i, B i = true)
    (fun B => ∏ i, bondU p₂ (B i))
  have hzero : (∑ B ∈ Finset.univ.filter (fun B : Fin N → Bool => ∃ i, B i = true),
      ∏ i, bondU p₂ (B i)) = 0 := by
    apply Finset.sum_eq_zero
    intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    obtain ⟨i, hi⟩ := hB
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [bondU]
    simp [hi]
  have hagree : (∑ B ∈ Finset.univ.filter (fun B : Fin N → Bool => ¬ ∃ i, B i = true),
      ∏ i, bondU p₂ (B i)) =
      (∑ B ∈ Finset.univ.filter (fun B : Fin N → Bool => ¬ ∃ i, B i = true),
      ∏ i, bondW p₂ (B i)) := by
    apply Finset.sum_congr rfl
    intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    apply Finset.prod_congr rfl
    intro i _
    simp only [bondU]
    have hn : ¬ (B i = true) := fun h => hB ⟨i, h⟩
    simp [hn]
  rw [hzero, zero_add] at hsplit
  rw [← hagree, hsplit, hU]

/-- The at-least-one-bond probability given annealing is
`1 - (1 - p₂) ^ N`. -/
private theorem inner_event (N : ℕ) (p₂ : ℝ) :
    (∑ B ∈ Finset.univ.filter (fun B : Fin N → Bool => ∃ i, B i = true),
      ∏ i, bondW p₂ (B i)) = 1 - (1 - p₂) ^ N := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin N → Bool))
    (fun B => ∃ i, B i = true)
    (fun B => ∏ i, bondW p₂ (B i))
  have htotal := inner_total N p₂
  have hcompl := inner_compl N p₂
  linarith [hsplit, htotal, hcompl]

/-- The repetitive at-least-one-ligation probability equals
`p₁ * (1 - (1 - p₂) ^ N)`: shared annealing happens with probability `p₁`,
and then at least one bond forms with probability `1 - (1 - p₂) ^ N`. -/
private theorem repetitive_closed (N : ℕ) (p₁ p₂ : ℝ) :
    repetitiveEventProb N p₁ p₂ = repetitiveLigationProb N p₁ p₂ := by
  have hfilter : (∑ AB ∈ repetitiveEvent N, repetitiveWeight N p₁ p₂ AB.1 AB.2) =
      (∑ AB : Bool × (Fin N → Bool),
        (if AB.1 = true ∧ (∃ i, AB.2 i = true)
          then repetitiveWeight N p₁ p₂ AB.1 AB.2 else 0)) := by
    simp only [repetitiveEvent, Finset.sum_filter]
  have hsplit : (∑ AB : Bool × (Fin N → Bool),
        (if AB.1 = true ∧ (∃ i, AB.2 i = true)
          then repetitiveWeight N p₁ p₂ AB.1 AB.2 else 0)) =
      (∑ A₀ : Bool, ∑ B : Fin N → Bool,
        (if A₀ = true ∧ (∃ i, B i = true)
          then repetitiveWeight N p₁ p₂ A₀ B else 0)) := by
    rw [Fintype.sum_prod_type]
  have hfalse : (∑ B : Fin N → Bool,
        (if (false : Bool) = true ∧ (∃ i, B i = true)
          then repetitiveWeight N p₁ p₂ false B else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro B _
    simp
  have htrue : (∑ B : Fin N → Bool,
        (if (true : Bool) = true ∧ (∃ i, B i = true)
          then repetitiveWeight N p₁ p₂ true B else 0)) =
      p₁ * (1 - (1 - p₂) ^ N) := by
    have h1 : (∑ B : Fin N → Bool,
          (if (true : Bool) = true ∧ (∃ i, B i = true)
            then repetitiveWeight N p₁ p₂ true B else 0)) =
        (∑ B ∈ Finset.univ.filter (fun B : Fin N → Bool => ∃ i, B i = true),
          repetitiveWeight N p₁ p₂ true B) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      by_cases h : ∃ i, B i = true
      · simp [h]
      · simp [h]
    have hw : ∀ B : Fin N → Bool,
        repetitiveWeight N p₁ p₂ true B = p₁ * ∏ i, bondW p₂ (B i) := by
      intro B
      simp only [repetitiveWeight, bondW]
      simp
    rw [h1]
    simp only [hw]
    rw [← Finset.mul_sum, inner_event]
  have hbool : (∑ A₀ : Bool, ∑ B : Fin N → Bool,
        (if A₀ = true ∧ (∃ i, B i = true)
          then repetitiveWeight N p₁ p₂ A₀ B else 0)) =
      (∑ B : Fin N → Bool,
        (if (true : Bool) = true ∧ (∃ i, B i = true)
          then repetitiveWeight N p₁ p₂ true B else 0)) +
      (∑ B : Fin N → Bool,
        (if (false : Bool) = true ∧ (∃ i, B i = true)
          then repetitiveWeight N p₁ p₂ false B else 0)) :=
    Fintype.sum_bool (fun A₀ : Bool => ∑ B : Fin N → Bool,
      (if A₀ = true ∧ (∃ i, B i = true)
        then repetitiveWeight N p₁ p₂ A₀ B else 0))
  simp only [repetitiveEventProb, repetitiveLigationProb]
  rw [hfilter, hsplit, hbool, htrue, hfalse, add_zero]

/-- Geometric sums over `Finset.range` are monotone in the base on
nonnegative bases. -/
private theorem sum_geoms_le (a b : ℝ) (N : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Finset.range N, a ^ k) ≤ ∑ k ∈ Finset.range N, b ^ k := by
  apply Finset.sum_le_sum
  intro k _
  exact pow_le_pow_left₀ ha hab k

/-- Geometric sums over `Finset.range` are strictly monotone in the base on
nonnegative bases for `2 ≤ N`. -/
private theorem sum_geoms_lt (a b : ℝ) (N : ℕ) (ha : 0 ≤ a) (hab : a < b)
    (hN : 2 ≤ N) :
    (∑ k ∈ Finset.range N, a ^ k) < ∑ k ∈ Finset.range N, b ^ k := by
  refine Finset.sum_lt_sum (fun k _ => pow_le_pow_left₀ ha (le_of_lt hab) k) ?_
  exact ⟨1, Finset.mem_range.mpr (lt_of_lt_of_le one_lt_two hN),
    pow_lt_pow_left₀ hab ha one_ne_zero⟩

/-- For `N ≥ 1` and `p₁, p₂ ∈ (0, 1)`, the advantage ratio is at least one,
with equality exactly when `N = 1`: both closed forms factor through the same
positive prefactor `p₁ * p₂` times geometric sums, ordered by their bases
`1 - p₂ ≤ 1 - p₁ * p₂`. -/
private theorem ratio_main (N : ℕ) (hN : 1 ≤ N)
    (p₁ p₂ : ℝ) (hp₁lo : 0 < p₁) (hp₁hi : p₁ < 1)
    (hp₂lo : 0 < p₂) (hp₂hi : p₂ < 1) :
    1 ≤ ligationAdvantageRatio N p₁ p₂ ∧
      (ligationAdvantageRatio N p₁ p₂ = 1 ↔ N = 1) := by
  have ha0 : 0 ≤ 1 - p₂ := by linarith [hp₂hi]
  have ha1 : 1 - p₂ < 1 := by linarith [hp₂lo]
  have hab_lt : 1 - p₂ < 1 - p₁ * p₂ := by
    have h : 0 < p₂ * (1 - p₁) := mul_pos hp₂lo (sub_pos.mpr hp₁hi)
    linarith [h]
  have hN0 : N ≠ 0 := by omega
  have hlow_pos : 0 < repetitiveLigationProb N p₁ p₂ := by
    simp only [repetitiveLigationProb]
    exact mul_pos hp₁lo (sub_pos.mpr (pow_lt_one₀ ha0 ha1 hN0))
  have hhigh : diverseLigationProb N p₁ p₂ =
      (∑ k ∈ Finset.range N, (1 - p₁ * p₂) ^ k) * (p₁ * p₂) := by
    simp only [diverseLigationProb]
    have h := (geom_sum_mul_neg (1 - p₁ * p₂) N).symm
    linear_combination h
  have hlow : repetitiveLigationProb N p₁ p₂ =
      (p₁ * p₂) * (∑ k ∈ Finset.range N, (1 - p₂) ^ k) := by
    simp only [repetitiveLigationProb]
    have h := (geom_sum_mul_neg (1 - p₂) N).symm
    linear_combination p₁ * h
  have hle : (∑ k ∈ Finset.range N, (1 - p₂) ^ k) ≤
      (∑ k ∈ Finset.range N, (1 - p₁ * p₂) ^ k) :=
    sum_geoms_le (1 - p₂) (1 - p₁ * p₂) N ha0 (le_of_lt hab_lt)
  have hpos : 0 ≤ p₁ * p₂ := le_of_lt (mul_pos hp₁lo hp₂lo)
  have hmul : (p₁ * p₂) * (∑ k ∈ Finset.range N, (1 - p₂) ^ k) ≤
      (p₁ * p₂) * (∑ k ∈ Finset.range N, (1 - p₁ * p₂) ^ k) := by
    have hnn := mul_nonneg hpos (sub_nonneg.mpr hle)
    linarith [hnn]
  have hR : 1 ≤ ligationAdvantageRatio N p₁ p₂ := by
    simp only [ligationAdvantageRatio]
    rw [le_div_iff₀ hlow_pos, hhigh, hlow]
    linarith [hmul]
  refine ⟨hR, ?_, ?_⟩
  · intro hR1
    by_contra hne
    have h2 : 2 ≤ N := by omega
    have hlt : (∑ k ∈ Finset.range N, (1 - p₂) ^ k) <
        (∑ k ∈ Finset.range N, (1 - p₁ * p₂) ^ k) :=
      sum_geoms_lt (1 - p₂) (1 - p₁ * p₂) N ha0 hab_lt h2
    have hnn := mul_pos (mul_pos hp₁lo hp₂lo) (sub_pos.mpr hlt)
    have h1lt : 1 < ligationAdvantageRatio N p₁ p₂ := by
      simp only [ligationAdvantageRatio]
      rw [lt_div_iff₀ hlow_pos, hhigh, hlow]
      linarith [hnn]
    exact absurd hR1 (ne_of_gt h1lt)
  · intro hN1
    simp only [ligationAdvantageRatio, diverseLigationProb, repetitiveLigationProb]
    rw [hN1]
    simp only [pow_one]
    have hne : p₁ * p₂ ≠ 0 := ne_of_gt (mul_pos hp₁lo hp₂lo)
    have hnum : 1 - (1 - p₁ * p₂) = p₁ * p₂ := by ring
    have hden : p₁ * (1 - (1 - p₂)) = p₁ * p₂ := by ring
    rw [hnum, hden]
    exact div_self hne

/-- Ligation advantage of compositionally diverse templates.

Consider a template offering `N ≥ 1` candidate ligation sites. Let `p₁ ∈ (0, 1)`
be the probability that a pair of substrate fragments anneals adjacently at a
site and `p₂ ∈ (0, 1)` the probability that a bond then forms. On a
compositionally diverse template, whose `N` sites are distinct and anneal
independently, the probability that at least one ligation occurs is
`p_high = 1 - (1 - p₁ * p₂) ^ N`; on a repetitive template, whose sites are
copies of one motif so that annealing happens to all sites or none, it is
`p_low = p₁ * (1 - (1 - p₂) ^ N)`. Their ratio `R = p_high / p_low` satisfies
`R ≥ 1`, with equality if and only if `N = 1`.

"High `C_k`" and "low `C_k`" label the two site models: the diverse model has
independent per-site annealing (`diverseWeight`, `diverseEventProb`) while the
repetitive model has shared all-or-none annealing (`repetitiveWeight`,
`repetitiveEventProb`).

Source of the ratio formula and of the conclusion that `R` exceeds 1 (stated
there for `p₁, p₂ < 1`, with the derivation in its supplementary data; the
reading of `N` as the number of sites, the two site models and the equality case
`N = 1` are not stated in its main text): J. Derr, M. L. Manapat, S. Rajamani,
K. Leu, R. Xulvi-Brunet, I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically
plausible mechanisms increase compositional diversity of nucleic acid
sequences", Nucleic Acids Research 40 (2012), 4711–4722, Results ("Experimental:
compositional diversity in template-directed ligation of DNA"),
https://doi.org/10.1093/nar/gks065. -/
public theorem ligation_diversity_advantage
    (N : ℕ) (hN : 1 ≤ N)
    (p₁ p₂ : ℝ) (hp₁lo : 0 < p₁) (hp₁hi : p₁ < 1)
    (hp₂lo : 0 < p₂) (hp₂hi : p₂ < 1) :
    diverseEventProb N p₁ p₂ = diverseLigationProb N p₁ p₂ ∧
    repetitiveEventProb N p₁ p₂ = repetitiveLigationProb N p₁ p₂ ∧
    1 ≤ ligationAdvantageRatio N p₁ p₂ ∧
      (ligationAdvantageRatio N p₁ p₂ = 1 ↔ N = 1) := by
  exact ⟨diverse_closed N p₁ p₂, repetitive_closed N p₁ p₂,
    ratio_main N hN p₁ p₂ hp₁lo hp₁hi hp₂lo hp₂hi⟩

end WantedExt.Biology.LigationDiversityAdvantageWanted
