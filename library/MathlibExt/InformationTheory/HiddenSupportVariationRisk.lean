/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Data.Finset.Powerset
import MathlibExt.Probability.Sampling.VertexSampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

public section

noncomputable section

open Finset
open scoped BigOperators
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.FiniteStatisticalDistance (sum_min_eq_one_sub_tvDist)
open MathlibExt.Probability.Sampling.VertexSampling (extensions sum_layer_containing)

namespace InformationTheory

-- Every unseen label occurs with the same multiplicity in the layer.
-- Evaluating the same identity at weight one determines that multiplicity.
private lemma hidden_layer_total {v r : ℕ} (hv : 0 < v) (hr : r ≤ v)
    (w : Fin v → ℝ) :
    let C := (univ : Finset (Fin v)).powersetCard r
    (∑ T ∈ C, ∑ j ∈ T, w j) / (C.card : ℝ) =
      ((r : ℝ) / v) * ∑ j, w j := by
  classical
  intro C
  let c : ℝ := extensions v r 1
  have raw (f : Fin v → ℝ) :
      (∑ T ∈ C, ∑ j ∈ T, f j) = c * ∑ j, f j := by
    calc
      _ = ∑ T ∈ C, ∑ j : Fin v, if j ∈ T then f j else 0 := by
        apply sum_congr rfl
        intro T _
        rw [sum_ite_mem, univ_inter]
      _ = ∑ j : Fin v, ∑ T ∈ C, if j ∈ T then f j else 0 := sum_comm
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        simpa only [C, c, singleton_subset_iff, card_singleton, card_univ,
          Fintype.card_fin] using
          (sum_layer_containing (D := {j}) (U := univ) (subset_univ _) r (f j))
  have sizes : (∑ T ∈ C, ∑ _j ∈ T, (1 : ℝ)) = (C.card : ℝ) * r := by
    calc
      _ = ∑ _T ∈ C, (r : ℝ) := by
        apply sum_congr rfl
        intro T hT
        simp [show T.card = r from (mem_powersetCard.mp hT).2]
      _ = _ := by simp
  have balance : (C.card : ℝ) * r = c * (v : ℝ) := by
    calc
      _ = ∑ T ∈ C, ∑ _j ∈ T, (1 : ℝ) := sizes.symm
      _ = _ := by simpa using raw (fun _ => 1)
  have hC : 0 < C.card := by
    simpa [C, card_powersetCard] using Nat.choose_pos hr
  have hCR : (C.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC).ne'
  have hvR : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
  rw [raw]
  field_simp [hCR, hvR]
  linear_combination -(∑ j, w j) * balance

/-- **Conditional Bayes risk in total variation for a hidden uniform support.**

There are $u$ seen labels and $v$ unseen labels. All seen labels belong to the
source support; its other $r<v$ labels form a uniform $r$-subset of the unseen
ones. The source is uniform on these $s=u+r>0$ labels. Its posterior predictive
report assigns $1/s$ to a seen label and $(r/v)/s$ to an unseen one. This report
minimizes conditional expected total variation, with risk $(r/s)(1-r/v)$.
Moreover, for every report $q$ on the seen and unseen labels with nonnegative
values summing to $1$, its conditional mean total variation loss (the average of
the total variation distance to the source over all $r$-subsets) is
$$R(q)=1-\sum_{i\text{ seen}}\min(1/s,q_i)-\frac{r}{v}\sum_{j\text{ unseen}}\min(1/s,q_j).$$

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Exercise VI.10(e,f), p. 665. Part (f) asks for a TV lower bound for the predictor
in (e). The exact conditional risk, overlap formula, and optimality for TV among
all probability reports are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem hidden_support_variation_risk (u v r : ℕ) (hs : 0 < u + r) (hr : r < v) :
    let t := 1 / ((u : ℝ) + r)
    let l := (r : ℝ) / v
    let C := (univ : Finset (Fin v)).powersetCard r
    let law := fun (T : Finset (Fin v)) =>
      Sum.elim (fun _ : Fin u => t) (fun j : Fin v => if j ∈ T then t else 0)
    let pred := Sum.elim (fun _ : Fin u => t) (fun _ : Fin v => l * t)
    let R := fun q : Fin u ⊕ Fin v → ℝ => (∑ T ∈ C, tvDist (law T) q) / C.card
    (∀ j, 0 ≤ pred j) ∧ (∑ j, pred j) = 1 ∧
      R pred = ((r : ℝ) * t) * (1 - l) ∧
      ∀ q : Fin u ⊕ Fin v → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 →
        R q = 1 - (∑ i : Fin u, min t (q (.inl i))) -
          l * (∑ j : Fin v, min t (q (.inr j))) ∧ R pred ≤ R q := by
  classical
  intro t l C law pred R
  have hsR : 0 < (u : ℝ) + r := by exact_mod_cast hs
  have hv : 0 < v := Nat.zero_lt_of_lt hr
  have hvR : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have ht : 0 < t := one_div_pos.mpr hsR
  have hl : 0 ≤ l := div_nonneg (Nat.cast_nonneg _) hvR.le
  have hl1 : l ≤ 1 := (div_le_one hvR).2 (by exact_mod_cast hr.le)
  have vl : (v : ℝ) * l = r := by dsimp only [l]; field_simp [hvR.ne']
  have total : (u : ℝ) * t + (r : ℝ) * t = 1 := by
    rw [← add_mul]
    dsimp only [t]
    field_simp [hsR.ne']
  have hc : 0 < C.card := by simpa [C, card_powersetCard] using Nat.choose_pos hr.le
  have hcR : (C.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc).ne'
  have normLaw (T : Finset (Fin v)) (hT : T ∈ C) : (∑ j, law T j) = 1 := by
    simp only [law, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      (mem_powersetCard.mp hT).2]
    exact total
  have posPred (j : Fin u ⊕ Fin v) : 0 ≤ pred j := by
    cases j with
    | inl i => exact ht.le
    | inr j => exact mul_nonneg hl ht.le
  have normPred : (∑ j, pred j) = 1 := by
    simp only [pred, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, vl]
    exact total
  have riskFormula (q : Fin u ⊕ Fin v → ℝ) (h₀ : ∀ j, 0 ≤ q j)
      (h₁ : (∑ j, q j) = 1) :
      R q = 1 - (∑ i : Fin u, min t (q (.inl i))) -
        l * (∑ j : Fin v, min t (q (.inr j))) := by
    let A := ∑ i : Fin u, min t (q (.inl i))
    let w := fun j : Fin v => min t (q (.inr j))
    have each (T : Finset (Fin v)) (hT : T ∈ C) :
        tvDist (law T) q = (1 - A) - ∑ j ∈ T, w j := by
      have overlap := sum_min_eq_one_sub_tvDist (normLaw T hT) h₁
      have obs :
          (∑ j, min (law T j) (q j)) = A + ∑ j ∈ T, w j := by
        rw [Fintype.sum_sum_type]
        change A + (∑ j : Fin v, min (if j ∈ T then t else 0) (q (.inr j))) = _
        congr 1
        calc
          _ = ∑ j : Fin v, if j ∈ T then w j else 0 := by
            apply sum_congr rfl
            intro j _
            by_cases hj : j ∈ T <;> simp [w, hj, min_eq_left (h₀ (.inr j))]
          _ = _ := by rw [sum_ite_mem, univ_inter]
      linarith only [overlap, obs]
    have avg : (∑ T ∈ C, ∑ j ∈ T, w j) / (C.card : ℝ) = l * ∑ j, w j :=
      hidden_layer_total hv hr.le w
    change (∑ T ∈ C, tvDist (law T) q) / (C.card : ℝ) = (1 - A) - l * ∑ j, w j
    rw [sum_congr rfl each, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, avg]
    field_simp [hcR]
  have small : l * t ≤ t := by simpa using mul_le_mul_of_nonneg_right hl1 ht.le
  have opt : R pred = ((r : ℝ) * t) * (1 - l) := by
    rw [riskFormula pred posPred normPred]
    simp only [pred, Sum.elim_inl, Sum.elim_inr, min_self, min_eq_right small,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have vlt : (v : ℝ) * (l * t) = (r : ℝ) * t := by rw [← mul_assoc, vl]
    calc
      _ = 1 - (u : ℝ) * t - l * ((r : ℝ) * t) := by
        linear_combination -l * vlt
      _ = _ := by linarith only [total]
  refine ⟨posPred, normPred, opt, ?_⟩
  intro q h₀ h₁
  refine ⟨riskFormula q h₀ h₁, ?_⟩
  let A := ∑ i : Fin u, min t (q (.inl i))
  let D := ∑ j : Fin v, min t (q (.inr j))
  have hA : A ≤ (u : ℝ) * t := by
    calc
      A ≤ ∑ _i : Fin u, t := sum_le_sum fun i _ => min_le_left _ _
      _ = _ := by simp
  have hAD : A + D ≤ 1 := by
    calc
      _ ≤ (∑ i : Fin u, q (.inl i)) + ∑ j : Fin v, q (.inr j) :=
        add_le_add (sum_le_sum fun _ _ => min_le_right _ _)
          (sum_le_sum fun _ _ => min_le_right _ _)
      _ = 1 := by simpa only [Fintype.sum_sum_type] using h₁
  rw [opt, riskFormula q h₀ h₁]
  change ((r : ℝ) * t) * (1 - l) ≤ 1 - A - l * D
  have rem : (r : ℝ) * t = 1 - (u : ℝ) * t := by linarith only [total]
  rw [rem]
  nlinarith only [mul_le_mul_of_nonneg_left hAD hl,
    mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hl1)]

end InformationTheory
