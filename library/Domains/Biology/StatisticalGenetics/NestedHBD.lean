/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.SingleClassHBD
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested 1R model for homozygosity by descent from layers of ancestors

The definitions `WantedExt.Biology.NestedHBDWanted.stateRate`,
`WantedExt.Biology.NestedHBDWanted.chiFirst`,
`WantedExt.Biology.NestedHBDWanted.retainProb`,
`WantedExt.Biology.NestedHBDWanted.firstChangeWeight`,
`WantedExt.Biology.NestedHBDWanted.condDest`,
`WantedExt.Biology.NestedHBDWanted.initWeight`,
`WantedExt.Biology.NestedHBDWanted.nestedTransition`,
`WantedExt.Biology.NestedHBDWanted.nestedEmission`,
`WantedExt.Biology.NestedHBDWanted.nestedPathMass`,
`WantedExt.Biology.NestedHBDWanted.realizedFraction`, and
`WantedExt.Biology.NestedHBDWanted.posteriorWeight` describe nested layers of ancestors.

## Main results

`WantedExt.Biology.NestedHBDWanted.nestedHBD_specification` specifies transition,
emission, stationary initialization, path, observation, and posterior laws for positive
layer counts, strictly increasing rates starting at zero, strictly interior mixing
coefficients, nonnegative marker distances, and finite nonempty allele types.

Source: T. Druet and M. Gautier, "A hidden Markov model to estimate
homozygous-by-descent probabilities associated with nested layers of ancestors",
Theoretical Population Biology (2022), Section 2.2, Eqs. (5)–(15) and Appendix
(stationarity), https://doi.org/10.1016/j.tpb.2022.03.001.
-/

@[expose] public section

namespace WantedExt.Biology.NestedHBDWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open WantedExt.Biology.SingleClassHBDWanted
open scoped ENNReal BigOperators

/-- Retention rate for a nested state: the layer rate $R_c$ for HBD class `c`
(`s.val < L`), and $R_L$ for the all-non-HBD state `K` (`s.val = L`). -/
noncomputable def stateRate (L : ℕ) (R : Fin (L + 1) → ℝ) (s : Fin (L + 1)) : ℝ :=
  if h : s.val < L then R ⟨s.val + 1, Nat.succ_lt_succ h⟩ else R (Fin.last L)

/-- First-change-in-layer probability $\chi_c = e^{-R_c d} - e^{-R_{c+1} d}$ (layers indexed from
$0$): the probability that the first coancestry change (going back in time) falls in layer `c`.
Distances are in Morgans. -/
noncomputable def chiFirst (L : ℕ) (R : Fin (L + 1) → ℝ) (d : ℝ) (c : Fin L) : ℝ :=
  Real.exp (-(R c.castSucc) * d) - Real.exp (-(R c.succ) * d)

/-- Diagonal retention matrix `T₀`: stay in the same state when no coancestry
change occurs, with probability `exp (-R_s * d)`. -/
noncomputable def retainProb (L : ℕ) (R : Fin (L + 1) → ℝ) (d : ℝ)
    (s t : Fin (L + 1)) : ℝ :=
  if s = t then Real.exp (-(stateRate L R s) * d) else 0

/-- First-change matrix `T_χ`: entry `(c, s)` is `χ_c` when the change layer `c`
is at or before the source state `s`, and `0` otherwise. -/
noncomputable def firstChangeWeight (L : ℕ) (R : Fin (L + 1) → ℝ) (d : ℝ)
    (c : Fin L) (s : Fin (L + 1)) : ℝ :=
  if c.val ≤ s.val then chiFirst L R d c else 0

/-- Conditional destinations `T_C` after a first change in layer `c`: `0` before `c`,
`ρ_c` at `c`, nested redraws strictly after `c`, and the all-non-HBD product at `K`. -/
noncomputable def condDest (L : ℕ) (ρ : Fin L → unitInterval)
    (c : Fin L) (t : Fin (L + 1)) : ℝ :=
  if _ : t.val < c.val then 0
  else if _ : t.val = c.val then (ρ c : ℝ)
  else if h : t.val < L then
    (∏ j : Fin L, if c.val ≤ j.val ∧ j.val < t.val then (1 - (ρ j : ℝ)) else 1) *
      (ρ ⟨t.val, h⟩ : ℝ)
  else ∏ j : Fin L, if c.val ≤ j.val then (1 - (ρ j : ℝ)) else 1

/-- Stationary initial weights `δ`: HBD class `c` has mass
`[∏_{j<c}(1-ρ_j)] ρ_c`, and `K` has mass `∏_j (1-ρ_j)`. -/
noncomputable def initWeight (L : ℕ) (ρ : Fin L → unitInterval)
    (s : Fin (L + 1)) : ℝ :=
  if h : s.val < L then
    (∏ j : Fin L, if j.val < s.val then (1 - (ρ j : ℝ)) else 1) * (ρ ⟨s.val, h⟩ : ℝ)
  else ∏ j : Fin L, (1 - (ρ j : ℝ))

/-- Nested transition matrix `T = T₀ + T_χᵀ T_C`. -/
noncomputable def nestedTransition (L : ℕ) (R : Fin (L + 1) → ℝ)
    (ρ : Fin L → unitInterval) (d : ℝ) (s t : Fin (L + 1)) : ℝ :=
  retainProb L R d s t +
    ∑ c : Fin L, firstChangeWeight L R d c s * condDest L ρ c t

/-- Nested emissions: every HBD class duplicates one sampled allele (as in the 1R
model), while `K` uses the Hardy–Weinberg offspring law with forgotten order. -/
noncomputable def nestedEmission {A : Type*} (L : ℕ) (p : PMF A)
    (s : Fin (L + 1)) : PMF (Sym2 A) :=
  emission p (decide (s.val < L))

/-- Stationary-initialized hidden-path mass on `n + 1` markers and `n` gaps. -/
noncomputable def nestedPathMass (L n : ℕ) (d : ℕ → ℝ) (R : Fin (L + 1) → ℝ)
    (ρ : Fin L → unitInterval) (s : Fin (n + 1) → Fin (L + 1)) : ℝ :=
  initWeight L ρ (s 0) * ∏ j : Fin n,
    nestedTransition L R ρ (d j) (s j.castSucc) (s j.succ)

/-- Realized fraction of markers in classes `1..c` along a hidden path: the uniform
average over markers of the class-membership indicator. -/
noncomputable def realizedFraction (L n : ℕ) (c : Fin L)
    (s : Fin (n + 1) → Fin (L + 1)) : ℝ :=
  (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1), (if (s m).val ≤ c.val then (1 : ℝ) else 0)

/-- Posterior weight of a hidden path given observations `g`: path mass times
emission products, divided by the observation marginal. -/
noncomputable def posteriorWeight {A : Type*} (L n : ℕ) (p : ℕ → PMF A)
    (Q : PMF (Fin (n + 1) → Fin (L + 1))) (O : PMF (Fin (n + 1) → Sym2 A))
    (g : ℕ → Sym2 A) (s : Fin (n + 1) → Fin (L + 1)) : ℝ :=
  (Q s).toReal * (∏ m : Fin (n + 1), (nestedEmission L (p m) (s m) (g m)).toReal) /
    (O (fun m => g m)).toReal

private lemma init_nonneg (L : ℕ) (ρ : Fin L → unitInterval) (s : Fin (L + 1)) :
    0 ≤ initWeight L ρ s := by
  unfold initWeight
  split_ifs
  · apply mul_nonneg
    · apply Finset.prod_nonneg
      intro j _
      split_ifs
      · exact sub_nonneg.mpr (ρ j).property.2
      · exact zero_le_one
    · exact (ρ _).property.1
  · exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (ρ j).property.2

private lemma init_prefix (L : ℕ) (ρ : Fin L → unitInterval) (k : ℕ) (hk : k ≤ L) :
    (∑ s : Fin (L + 1), if s.val < k then initWeight L ρ s else 0) =
      1 - ∏ j : Fin L, if j.val < k then 1 - (ρ j : ℝ) else 1 := by
  classical
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.not_lt.mpr hk, ite_false, add_zero]
  have hp := Finset.prod_one_sub_ordered (Finset.univ.filter fun j : Fin L => j.val < k)
    (fun j => (ρ j : ℝ))
  rw [Finset.prod_filter] at hp
  have hs : (∑ j : Fin L, if j.val < k then initWeight L ρ j.castSucc else 0) =
      ∑ i ∈ Finset.univ.filter (fun j : Fin L => j.val < k),
        (ρ i : ℝ) * (∏ j ∈ ((Finset.univ.filter (fun j : Fin L => j.val < k)).filter
          (fun j => j < i)), (1 - (ρ j : ℝ))) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k
    · simp only [hi, ite_true, initWeight, Fin.val_castSucc, i.isLt, dite_true]
      rw [mul_comm, Finset.prod_filter, Finset.prod_filter]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have hij : (j < i) = (j.val < i.val) := rfl
      simp only [hij]
      split_ifs <;> simp_all; omega
    · simp only [hi, ite_false]
  rw [hs]
  linarith

private lemma init_total (L : ℕ) (ρ : Fin L → unitInterval) :
    ∑ s : Fin (L + 1), initWeight L ρ s = 1 := by
  have hp := init_prefix L ρ L le_rfl
  rw [Fin.sum_univ_castSucc] at hp ⊢
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ite_false, add_zero,
    Fin.is_lt, ite_true] at hp
  have hl : initWeight L ρ (Fin.last L) = ∏ j : Fin L, (1 - (ρ j : ℝ)) := by
    simp [initWeight]
  rw [hl]
  linarith

private lemma init_tail (L : ℕ) (ρ : Fin L → unitInterval) (c : Fin L) :
    (∑ s : Fin (L + 1), if c.val ≤ s.val then initWeight L ρ s else 0) =
      ∏ j : Fin L, if j.val < c.val then 1 - (ρ j : ℝ) else 1 := by
  have hp := init_prefix L ρ c.val c.isLt.le
  have ht := init_total L ρ
  have hs : (∑ s : Fin (L + 1), if s.val < c.val then initWeight L ρ s else 0) +
      (∑ s : Fin (L + 1), if c.val ≤ s.val then initWeight L ρ s else 0) =
      ∑ s : Fin (L + 1), initWeight L ρ s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s.val < c.val <;> simp [h, Nat.le_of_not_gt, Nat.not_le_of_gt]
  linarith

private lemma prefix_interval (L : ℕ) (ρ : Fin L → unitInterval)
    (c k : ℕ) (hck : c ≤ k) :
    (∏ j : Fin L, if j.val < c then 1 - (ρ j : ℝ) else 1) *
      (∏ j : Fin L, if c ≤ j.val ∧ j.val < k then 1 - (ρ j : ℝ) else 1) =
      ∏ j : Fin L, if j.val < k then 1 - (ρ j : ℝ) else 1 := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp_all <;> omega

private lemma cond_weighted (L : ℕ) (ρ : Fin L → unitInterval)
    (c : Fin L) (t : Fin (L + 1)) :
    (∏ j : Fin L, if j.val < c.val then 1 - (ρ j : ℝ) else 1) * condDest L ρ c t =
      if c.val ≤ t.val then initWeight L ρ t else 0 := by
  by_cases hlt : t.val < c.val
  · simp [condDest, hlt, Nat.not_le_of_gt hlt]
  · have hct : c.val ≤ t.val := Nat.le_of_not_gt hlt
    simp only [hct, ite_true, condDest, hlt, dite_false]
    by_cases heq : t.val = c.val
    · have ht : t.val < L := heq ▸ c.isLt
      have he : (⟨t.val, ht⟩ : Fin L) = c := Fin.ext heq
      simp only [dite_true, initWeight, ht, he]
      simp [heq]
    · simp only [heq, dite_false]
      by_cases ht : t.val < L
      · simp only [ht, dite_true, initWeight]
        rw [← mul_assoc, prefix_interval L ρ c.val t.val hct]
      · simp only [ht, dite_false, initWeight]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j.val < c.val <;> simp [hj, Nat.le_of_not_gt, Nat.not_le_of_gt]

private lemma init_first (L : ℕ) (hL : 0 < L) (ρ : Fin L → unitInterval)
    (t : Fin (L + 1)) : initWeight L ρ t = condDest L ρ ⟨0, hL⟩ t := by
  have h := cond_weighted L ρ ⟨0, hL⟩ t
  simpa using h.symm

private lemma cond_total (L : ℕ) (ρ : Fin L → unitInterval)
    (hρ₁ : ∀ c, (ρ c : ℝ) < 1) (c : Fin L) :
    ∑ t : Fin (L + 1), condDest L ρ c t = 1 := by
  have hp : 0 < ∏ j : Fin L, if j.val < c.val then 1 - (ρ j : ℝ) else 1 := by
    apply Finset.prod_pos
    intro j _
    split_ifs
    · exact sub_pos.mpr (hρ₁ j)
    · exact zero_lt_one
  apply (mul_left_cancel₀ (ne_of_gt hp))
  rw [Finset.mul_sum]
  simp_rw [cond_weighted]
  rw [init_tail, mul_one]

private lemma chi_prefix (L : ℕ) (R : Fin (L + 1) → ℝ) (hR₀ : R 0 = 0)
    (x : ℝ) (k : Fin (L + 1)) :
    (∑ i : Fin L, if i.val < k.val then chiFirst L R x i else 0) =
      1 - Real.exp (-(R k) * x) := by
  induction k using Fin.induction with
  | zero => simp [hR₀]
  | succ k ih =>
    have hs : (∑ i : Fin L, if i.val < k.succ.val then chiFirst L R x i else 0) =
        (∑ i : Fin L, if i.val < k.castSucc.val then chiFirst L R x i else 0) +
          chiFirst L R x k := by
      have hk : chiFirst L R x k = ∑ i : Fin L,
          if i = k then chiFirst L R x i else 0 := by simp
      rw [hk, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases heq : i = k
      · subst i
        simp
      · have hne : i.val ≠ k.val := fun h => heq (Fin.ext h)
        simp only [Fin.val_succ, Fin.val_castSucc, heq, ite_false, add_zero]
        have hi : (i.val < k.val + 1) ↔ i.val < k.val := by omega
        simp only [hi]
    rw [hs, ih, chiFirst]
    ring

private lemma cond_nonneg (L : ℕ) (ρ : Fin L → unitInterval)
    (c : Fin L) (t : Fin (L + 1)) : 0 ≤ condDest L ρ c t := by
  unfold condDest
  split_ifs
  · exact le_rfl
  · exact (ρ c).property.1
  · apply mul_nonneg
    · apply Finset.prod_nonneg
      intro j _
      split_ifs
      · exact sub_nonneg.mpr (ρ j).property.2
      · exact zero_le_one
    · exact (ρ _).property.1
  · apply Finset.prod_nonneg
    intro j _
    split_ifs
    · exact sub_nonneg.mpr (ρ j).property.2
    · exact zero_le_one

private lemma first_total (L : ℕ) (R : Fin (L + 1) → ℝ) (hR₀ : R 0 = 0)
    (x : ℝ) (s : Fin (L + 1)) :
    (∑ c : Fin L, firstChangeWeight L R x c s) =
      1 - Real.exp (-(stateRate L R s) * x) := by
  by_cases hs : s.val < L
  · simpa only [firstChangeWeight, stateRate, hs, dite_true, Fin.val_succ,
      Nat.lt_succ_iff, Fin.succ] using chi_prefix L R hR₀ x (⟨s.val, hs⟩ : Fin L).succ
  · have he : s = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
    subst s
    simpa [firstChangeWeight, stateRate, Fin.is_lt, Nat.le_of_lt] using
      chi_prefix L R hR₀ x (Fin.last L)

private lemma transition_nonneg (L : ℕ) (R : Fin (L + 1) → ℝ) (hR : StrictMono R)
    (ρ : Fin L → unitInterval) (x : ℝ) (hx : 0 ≤ x) (s t : Fin (L + 1)) :
    0 ≤ nestedTransition L R ρ x s t := by
  apply add_nonneg
  · unfold retainProb
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · apply Finset.sum_nonneg
    intro c _
    apply mul_nonneg _ (cond_nonneg L ρ c t)
    unfold firstChangeWeight
    split_ifs
    · unfold chiFirst
      apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      have hr := hR.monotone (show c.castSucc ≤ c.succ from by simp [Fin.le_iff_val_le_val])
      nlinarith
    · exact le_rfl

private lemma transition_row (L : ℕ) (R : Fin (L + 1) → ℝ) (hR₀ : R 0 = 0)
    (ρ : Fin L → unitInterval) (hρ₁ : ∀ c, (ρ c : ℝ) < 1)
    (x : ℝ) (s : Fin (L + 1)) :
    ∑ t : Fin (L + 1), nestedTransition L R ρ x s t = 1 := by
  classical
  simp only [nestedTransition, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, cond_total L ρ hρ₁, mul_one]
  rw [first_total L R hR₀]
  simp [retainProb]

private lemma transition_stationary (L : ℕ) (R : Fin (L + 1) → ℝ) (hR₀ : R 0 = 0)
    (ρ : Fin L → unitInterval) (x : ℝ) (t : Fin (L + 1)) :
    (∑ s : Fin (L + 1), initWeight L ρ s * nestedTransition L R ρ x s t) =
      initWeight L ρ t := by
  classical
  have hc : ∀ c : Fin L,
      (∑ s : Fin (L + 1), initWeight L ρ s * firstChangeWeight L R x c s) =
        chiFirst L R x c *
          (∏ j : Fin L, if j.val < c.val then 1 - (ρ j : ℝ) else 1) := by
    intro c
    rw [← init_tail L ρ c, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [firstChangeWeight]
    split_ifs <;> ring
  have hd : (∑ s : Fin (L + 1), initWeight L ρ s * retainProb L R x s t) =
      initWeight L ρ t * Real.exp (-(stateRate L R t) * x) := by
    simp [retainProb, mul_ite, eq_comm]
  have hs : (∑ s : Fin (L + 1), initWeight L ρ s *
      ∑ c : Fin L, firstChangeWeight L R x c s * condDest L ρ c t) =
        initWeight L ρ t * (∑ c : Fin L, firstChangeWeight L R x c t) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [hc, mul_assoc, cond_weighted]
    unfold firstChangeWeight
    split_ifs <;> ring
  simp only [nestedTransition, mul_add, Finset.sum_add_distrib]
  rw [hd, hs, first_total L R hR₀]
  ring

private lemma cond_cases (L : ℕ) (ρ : Fin L → unitInterval)
    (c : Fin L) (t : Fin (L + 1)) :
    (t.val < c.val → condDest L ρ c t = 0) ∧
    (t.val = c.val → condDest L ρ c t = (ρ c : ℝ)) ∧
    (∀ h : t.val < L, c.val < t.val → condDest L ρ c t =
      (∏ j : Fin L, if c.val ≤ j.val ∧ j.val < t.val then 1 - (ρ j : ℝ) else 1) *
        (ρ ⟨t.val, h⟩ : ℝ)) ∧
    (t.val = L → condDest L ρ c t =
      ∏ j : Fin L, if c.val ≤ j.val then 1 - (ρ j : ℝ) else 1) := by
  refine ⟨fun h => by simp [condDest, h], ?_, ?_, ?_⟩
  · intro h
    simp [condDest, h]
  · intro h hc
    simp [condDest, Nat.not_lt.mpr hc.le, ne_of_gt hc, h]
  · intro h
    simp [condDest, h, Nat.not_lt.mpr c.isLt.le, ne_of_gt c.isLt]

private lemma path_snoc (L n : ℕ) (d : ℕ → ℝ) (R : Fin (L + 1) → ℝ)
    (ρ : Fin L → unitInterval) (s : Fin (n + 1) → Fin (L + 1)) (t : Fin (L + 1)) :
    nestedPathMass L (n + 1) d R ρ (Fin.snoc s t) =
      nestedPathMass L n d R ρ s * nestedTransition L R ρ (d n) (s (Fin.last n)) t := by
  unfold nestedPathMass
  rw [Fin.prod_univ_castSucc]
  simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    Fin.val_last, Fin.val_castSucc]
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  rw [h0, Fin.snoc_castSucc]
  ring

private lemma path_moment (L n : ℕ) (d : ℕ → ℝ) (R : Fin (L + 1) → ℝ)
    (hR₀ : R 0 = 0) (ρ : Fin L → unitInterval) (hρ₁ : ∀ c, (ρ c : ℝ) < 1)
    (m : Fin (n + 1)) (f : Fin (L + 1) → ℝ) :
    (∑ s : Fin (n + 1) → Fin (L + 1), nestedPathMass L n d R ρ s * f (s m)) =
      ∑ t : Fin (L + 1), initWeight L ρ t * f t := by
  classical
  induction n generalizing f with
  | zero =>
    rw [← (Fin.snocEquiv (fun _ : Fin 1 => Fin (L + 1))).sum_comp
      (fun s => nestedPathMass L 0 d R ρ s * f (s m)), Fintype.sum_prod_type]
    have hm : m = 0 := Fin.eq_zero m
    subst m
    simp [nestedPathMass, Fin.snoc]
  | succ n ih =>
    refine Fin.lastCases ?_ (fun m => ?_) m
    · rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin (L + 1))).sum_comp
        (fun s => nestedPathMass L (n + 1) d R ρ s * f (s (Fin.last (n + 1)))),
        Fintype.sum_prod_type]
      change (∑ t, ∑ s : Fin (n + 1) → Fin (L + 1),
        nestedPathMass L (n + 1) d R ρ (Fin.snoc s t) *
          f ((Fin.snoc s t : Fin (n + 2) → Fin (L + 1)) (Fin.last (n + 1)))) = _
      simp only [path_snoc, Fin.snoc_last, mul_assoc]
      have hi : ∀ t : Fin (L + 1),
          (∑ s : Fin (n + 1) → Fin (L + 1), nestedPathMass L n d R ρ s *
            (nestedTransition L R ρ (d n) (s (Fin.last n)) t * f t)) =
          ∑ u : Fin (L + 1), initWeight L ρ u *
            (nestedTransition L R ρ (d n) u t * f t) := fun t =>
        ih (Fin.last n) (fun u => nestedTransition L R ρ (d n) u t * f t)
      simp_rw [hi]
      apply Finset.sum_congr rfl
      intro t _
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [transition_stationary L R hR₀]
    · rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Fin (L + 1))).sum_comp
        (fun s => nestedPathMass L (n + 1) d R ρ s * f (s m.castSucc)),
        Fintype.sum_prod_type, Finset.sum_comm]
      change (∑ s : Fin (n + 1) → Fin (L + 1), ∑ t,
        nestedPathMass L (n + 1) d R ρ (Fin.snoc s t) *
          f ((Fin.snoc s t : Fin (n + 2) → Fin (L + 1)) m.castSucc)) = _
      simp only [path_snoc, Fin.snoc_castSucc]
      have hs : ∀ s : Fin (n + 1) → Fin (L + 1),
          (∑ t, nestedPathMass L n d R ρ s *
            nestedTransition L R ρ (d n) (s (Fin.last n)) t * f (s m)) =
          nestedPathMass L n d R ρ s * f (s m) := by
        intro s
        rw [← Finset.sum_mul, ← Finset.mul_sum, transition_row L R hR₀ ρ hρ₁, mul_one]
      simp_rw [hs]
      exact ih m f

private lemma fraction_bounds (L n : ℕ) (c : Fin L)
    (s : Fin (n + 1) → Fin (L + 1)) :
    0 ≤ realizedFraction L n c s ∧ realizedFraction L n c s ≤ 1 := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  unfold realizedFraction
  constructor
  · apply mul_nonneg (inv_nonneg.mpr hn.le)
    apply Finset.sum_nonneg
    intro m _
    split_ifs <;> norm_num
  · rw [inv_mul_eq_div]
    apply (div_le_one hn).mpr
    calc
      (∑ m : Fin (n + 1), if (s m).val ≤ c.val then (1 : ℝ) else 0) ≤
          ∑ _m : Fin (n + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m _
        split_ifs <;> norm_num
      _ = (n + 1 : ℝ) := by simp

/-- **Nested 1R model for homozygosity by descent from layers of ancestors.** With
`L ≥ 1` layers, rates `0 = R₀ < R₁ < … < R_L`, mixing coefficients `ρ₁,…,ρ_L ∈ (0,1)`,
and nonnegative inter-marker genetic distances, the hidden genome is a Markov chain on
`K = L+1` states (`c = 1,…,L` HBD in layer `c`, `K` non-HBD everywhere) with transition
matrix `T = T₀ + T_χᵀ T_C` below. `χ_c = e^{-R_{c-1} d} - e^{-R_c d}` is the
first-change-in-layer probability; `T₀` retains the state when no coancestry change
occurs; `T_C` redraws destinations after a first change, applying layer `c`'s 1R model
to positions non-HBD in earlier layers. HBD emissions duplicate an allele (as in the 1R
model) for every class, while state-`K` emissions have unordered Hardy–Weinberg masses
`pᵢ²` and `2 pᵢ pⱼ`.

`δ` (the first row of `T_C`) is a stationary distribution: `δ T = δ` for every distance `d ≥ 0`.
Stationary initialization
gives marginal class probabilities `δ_c` at every marker and expected class fractions
`δ_c`, here expressed for every normalized nonnegative choice of marker weights, with
the uniform-weight specialization `w m = (n+1 : ℝ)⁻¹` stated explicitly. There
are `n + 1` markers, indexed by `Fin (n + 1)`; alleles form a finite nonempty type with
decidable equality and each marker has a normalized law `p`. Given the hidden states,
marker emissions are independent, as expressed by the product in the observation-law
clause. The expected inbreeding up to layer `c` is `1 - ∏_{j≤c}(1-ρ_j)`, so the `ρ_c`
keep their inbreeding-coefficient interpretation; the prior mean of `realizedFraction`
is stated as its own conjunct. The realized fraction along a genome is
a random variable in `[0,1]` (`0` or `1` at a single marker); its posterior mean given
observations is the average over markers of the posterior probabilities of classes
`1,…,c`. For `L = 1` the model is the 1R model.

Source: T. Druet and M. Gautier, "A hidden Markov model to estimate
homozygous-by-descent probabilities associated with nested layers of ancestors",
Theoretical Population Biology (2022), Section 2.2, Eqs. (5)–(15) and Appendix
(stationarity), https://doi.org/10.1016/j.tpb.2022.03.001. -/
public theorem nestedHBD_specification
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    (L : ℕ) (hL : 0 < L)
    (n : ℕ) (d : ℕ → ℝ) (hd : ∀ j : Fin n, 0 ≤ d j)
    (R : Fin (L + 1) → ℝ) (hR₀ : R 0 = 0) (hR : StrictMono R)
    (ρ : Fin L → unitInterval)
    (hρ₀ : ∀ c, 0 < (ρ c : ℝ)) (hρ₁ : ∀ c, (ρ c : ℝ) < 1)
    (p : ℕ → PMF A) :
    (∀ x : ℝ, 0 ≤ x →
      (∀ c : Fin L, (∑ i : Fin L, (if i.val ≤ c.val then chiFirst L R x i else 0)) =
        1 - Real.exp (-(R c.succ) * x)) ∧
      (∀ (c : Fin L) (t : Fin (L + 1)),
        (t.val < c.val → condDest L ρ c t = 0) ∧
        (t.val = c.val → condDest L ρ c t = (ρ c : ℝ)) ∧
        (∀ h : t.val < L, c.val < t.val →
          condDest L ρ c t =
            (∏ j : Fin L, if c.val ≤ j.val ∧ j.val < t.val then (1 - (ρ j : ℝ)) else 1) *
              (ρ ⟨t.val, h⟩ : ℝ)) ∧
        (t.val = L → condDest L ρ c t =
          ∏ j : Fin L, if c.val ≤ j.val then (1 - (ρ j : ℝ)) else 1)) ∧
      (∀ s t : Fin (L + 1), nestedTransition L R ρ x s t =
        retainProb L R x s t +
          ∑ c : Fin L, firstChangeWeight L R x c s * condDest L ρ c t) ∧
      (∀ s t : Fin (L + 1), 0 ≤ nestedTransition L R ρ x s t) ∧
      (∀ s : Fin (L + 1), ∑ t : Fin (L + 1), nestedTransition L R ρ x s t = 1) ∧
      (∀ t : Fin (L + 1),
        ∑ s : Fin (L + 1), initWeight L ρ s * nestedTransition L R ρ x s t =
          initWeight L ρ t)) ∧
    (∀ m : ℕ, ∀ s : Fin (L + 1), ∀ a b : A,
      (nestedEmission L (p m) s (Sym2.mk a b)).toReal =
        (if s.val < L then (if a = b then (p m a).toReal else 0)
        else (if a = b then (p m a).toReal ^ 2
          else 2 * (p m a).toReal * (p m b).toReal))) ∧
    ((∀ s : Fin (L + 1), 0 ≤ initWeight L ρ s) ∧
      (∑ s : Fin (L + 1), initWeight L ρ s) = 1 ∧
      (∀ t : Fin (L + 1), initWeight L ρ t = condDest L ρ ⟨0, hL⟩ t) ∧
      (∀ c : Fin L,
        (∑ s : Fin (L + 1), (if s.val ≤ c.val then initWeight L ρ s else 0)) =
          1 - ∏ j : Fin L, (if j.val ≤ c.val then (1 - (ρ j : ℝ)) else 1))) ∧
    ((∀ (s : Fin 1 → Fin (L + 1)) (c : Fin L),
        realizedFraction L 0 c s = 0 ∨ realizedFraction L 0 c s = 1) ∧
      (∀ (s : Fin (n + 1) → Fin (L + 1)) (c : Fin L),
        0 ≤ realizedFraction L n c s ∧ realizedFraction L n c s ≤ 1)) ∧
    (∃ Q : PMF (Fin (n + 1) → Fin (L + 1)),
      (∀ s, (Q s).toReal = nestedPathMass L n d R ρ s) ∧
      (∀ m : Fin (n + 1), ∀ c : Fin (L + 1),
        ((Q.map (fun s => s m)) c).toReal = initWeight L ρ c) ∧
      (∀ w : Fin (n + 1) → ℝ, (∀ m, 0 ≤ w m) → (∑ m, w m) = 1 →
        ∀ c : Fin (L + 1),
          (∑ s, (Q s).toReal * ∑ m, w m * (if s m = c then (1 : ℝ) else 0)) =
            initWeight L ρ c) ∧
      (∀ c : Fin (L + 1),
        (∑ s, (Q s).toReal * ∑ m, (n + 1 : ℝ)⁻¹ * (if s m = c then (1 : ℝ) else 0)) =
          initWeight L ρ c) ∧
      (∀ c : Fin L,
        (∑ s, (Q s).toReal * realizedFraction L n c s) =
          1 - ∏ j : Fin L, (if j.val ≤ c.val then (1 - (ρ j : ℝ)) else 1)) ∧
      (∃ O : PMF (Fin (n + 1) → Sym2 A),
        (∀ g : ℕ → Sym2 A,
          (O (fun m => g m)).toReal =
            ∑ s, (Q s).toReal * ∏ m : Fin (n + 1),
              (nestedEmission L (p m) (s m) (g m)).toReal) ∧
        (∀ g : ℕ → Sym2 A, (O (fun m => g m)).toReal ≠ 0 → ∀ c : Fin L,
          (∑ s, posteriorWeight L n p Q O g s * realizedFraction L n c s) =
            (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1),
              ∑ s, (if (s m).val ≤ c.val then posteriorWeight L n p Q O g s else 0)))) ∧
    (∀ (R₁ : ℝ) (ρ₁ : unitInterval) (x : ℝ), 0 ≤ x →
      let R' : Fin (1 + 1) → ℝ := fun i => if i.val = 0 then 0 else R₁;
      let ρ' : Fin 1 → unitInterval := fun _ => ρ₁;
      (∀ s t : Fin (1 + 1),
        nestedTransition 1 R' ρ' x s t =
          transition R₁ ρ₁ x (decide (s.val = 0)) (decide (t.val = 0))) ∧
      (∀ s : Fin (1 + 1),
        initWeight 1 ρ' s = stateMass ρ₁ (decide (s.val = 0))) ∧
      (∀ (p₁ : PMF A) (s : Fin (1 + 1)),
        nestedEmission 1 p₁ s = emission p₁ (decide (s.val = 0))))
    := by
  classical
  have hi := init_total L ρ
  have hmoment := path_moment L n d R hR₀ ρ hρ₁
  have hnonneg : ∀ s : Fin (n + 1) → Fin (L + 1), 0 ≤ nestedPathMass L n d R ρ s := by
    intro s
    apply mul_nonneg (init_nonneg L ρ (s 0))
    apply Finset.prod_nonneg
    intro j _
    exact transition_nonneg L R hR ρ (d j) (hd j) _ _
  have htotal : (∑ s : Fin (n + 1) → Fin (L + 1), nestedPathMass L n d R ρ s) = 1 := by
    have ht := hmoment 0 (fun _ => 1)
    simp only [mul_one] at ht
    exact ht.trans hi
  let Q : PMF (Fin (n + 1) → Fin (L + 1)) := PMF.ofFintype
    (fun s => ENNReal.ofReal (nestedPathMass L n d R ρ s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hnonneg s), htotal]
      exact ENNReal.ofReal_one)
  have hQ : ∀ s, (Q s).toReal = nestedPathMass L n d R ρ s := fun s =>
    ENNReal.toReal_ofReal (hnonneg s)
  have hQmoment : ∀ (m : Fin (n + 1)) (f : Fin (L + 1) → ℝ),
      (∑ s, (Q s).toReal * f (s m)) = ∑ t, initWeight L ρ t * f t := by
    intro m f
    simp_rw [hQ]
    exact hmoment m f
  have hw : ∀ w : Fin (n + 1) → ℝ, (∑ m, w m) = 1 → ∀ c : Fin (L + 1),
      (∑ s, (Q s).toReal * ∑ m, w m * (if s m = c then (1 : ℝ) else 0)) =
        initWeight L ρ c := by
    intro w hw c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have he : ∀ m : Fin (n + 1),
        (∑ s, (Q s).toReal * (w m * (if s m = c then (1 : ℝ) else 0))) =
          w m * initWeight L ρ c := by
      intro m
      calc
        _ = w m * ∑ s, (Q s).toReal * (if s m = c then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = w m * initWeight L ρ c := by
          rw [hQmoment m (fun t => if t = c then 1 else 0)]
          simp
    simp_rw [he]
    rw [← Finset.sum_mul, hw, one_mul]
  have hunif : (∑ _m : Fin (n + 1), (n + 1 : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ⟨Q, hQ, ?_, fun w _ hw' => hw w hw', hw _ hunif, ?_, ?_⟩, ?_⟩
  · intro x hx
    refine ⟨?_, cond_cases L ρ, fun _ _ => rfl,
      transition_nonneg L R hR ρ x hx, transition_row L R hR₀ ρ hρ₁ x,
      transition_stationary L R hR₀ ρ x⟩
    intro c
    simpa only [Fin.val_succ, Nat.lt_succ_iff] using chi_prefix L R hR₀ x c.succ
  · intro m s a b
    have he := (singleClassHBD_specification A n d hd 1 zero_lt_one
      (ρ ⟨0, hL⟩) (hρ₀ _) (hρ₁ _) p).2.1 m a b
    by_cases hs : s.val < L
    · simpa only [nestedEmission, hs, decide_true, ite_true] using he.1
    · simpa only [nestedEmission, hs, decide_false, ite_false] using he.2
  · refine ⟨init_nonneg L ρ, hi, init_first L hL ρ, ?_⟩
    intro c
    simpa only [Nat.lt_succ_iff] using init_prefix L ρ (c.val + 1) (Nat.succ_le_of_lt c.isLt)
  · refine ⟨?_, fun s c => fraction_bounds L n c s⟩
    intro s c
    have hf : realizedFraction L 0 c s =
        (if (s 0).val ≤ c.val then (1 : ℝ) else 0) := by
      unfold realizedFraction
      rw [Fin.sum_univ_one (fun m : Fin 1 => if (s m).val ≤ c.val then (1 : ℝ) else 0)]
      norm_num
    rw [hf]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro m c
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · calc
        _ = ∑ s, (Q s).toReal * (if c = s m then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases h : c = s m <;> simp [h]
        _ = initWeight L ρ c := by
          rw [hQmoment m (fun t => if c = t then 1 else 0)]
          simp
    · intro s _
      split_ifs
      · exact Q.apply_ne_top s
      · exact ENNReal.zero_ne_top
  · intro c
    unfold realizedFraction
    have he : ∀ m : Fin (n + 1),
        (∑ s, (Q s).toReal * (if (s m).val ≤ c.val then (1 : ℝ) else 0)) =
          1 - ∏ j : Fin L, if j.val ≤ c.val then 1 - (ρ j : ℝ) else 1 := by
      intro m
      rw [hQmoment m (fun t => if t.val ≤ c.val then 1 else 0)]
      simp only [mul_ite, mul_one, mul_zero]
      simpa only [Nat.lt_succ_iff] using init_prefix L ρ (c.val + 1) (Nat.succ_le_of_lt c.isLt)
    calc
      _ = (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1),
          ∑ s, (Q s).toReal * (if (s m).val ≤ c.val then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        simp_rw [he]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · let f (g : Fin (n + 1) → Sym2 A) : ℝ :=
      ∑ s, (Q s).toReal * ∏ m : Fin (n + 1), (nestedEmission L (p m) (s m) (g m)).toReal
    have hf : ∀ g, 0 ≤ f g := by
      intro g
      apply Finset.sum_nonneg
      intro s _
      exact mul_nonneg ENNReal.toReal_nonneg
        (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hftotal : ∑ g, f g = 1 := by
      unfold f
      rw [Finset.sum_comm]
      have hh : ∀ s : Fin (n + 1) → Fin (L + 1),
          (∑ g : Fin (n + 1) → Sym2 A, (Q s).toReal *
            ∏ m : Fin (n + 1), (nestedEmission L (p m) (s m) (g m)).toReal) =
          (Q s).toReal * ∏ m : Fin (n + 1),
            ∑ g : Sym2 A, (nestedEmission L (p m) (s m) g).toReal := by
        intro s
        rw [← Finset.mul_sum, Fintype.prod_sum]
      simp_rw [hh]
      have he : ∀ (s : Fin (n + 1) → Fin (L + 1)) (m : Fin (n + 1)),
          (∑ g : Sym2 A, (nestedEmission L (p m) (s m) g).toReal) = 1 := by
        intro s m
        have ht := (nestedEmission L (p m) (s m)).tsum_coe
        rw [tsum_fintype] at ht
        rw [← ENNReal.toReal_sum (fun g _ =>
          (nestedEmission L (p m) (s m)).apply_ne_top g), ht]
        rfl
      simp_rw [he]
      simp only [Finset.prod_const_one, mul_one]
      simp_rw [hQ]
      exact htotal
    let O : PMF (Fin (n + 1) → Sym2 A) := PMF.ofFintype
      (fun g => ENNReal.ofReal (f g)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => hf g), hftotal]
        exact ENNReal.ofReal_one)
    have hO : ∀ g, (O g).toReal = f g := fun g => ENNReal.toReal_ofReal (hf g)
    refine ⟨O, fun g => hO (fun m => g m), ?_⟩
    intro g _ c
    unfold realizedFraction
    calc
      _ = (n + 1 : ℝ)⁻¹ * ∑ m : Fin (n + 1),
          ∑ s, posteriorWeight L n p Q O g s *
            (if (s m).val ≤ c.val then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by simp only [mul_ite, mul_one, mul_zero]
  · intro R₁ ρ₁ x _
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      fin_cases s <;> fin_cases t <;>
        simp [nestedTransition, retainProb, stateRate, firstChangeWeight, chiFirst,
          condDest, transition, stateMass]
    · intro s
      fin_cases s <;> simp [initWeight, stateMass]
    · intro p₁ s
      fin_cases s <;> rfl

end WantedExt.Biology.NestedHBDWanted
