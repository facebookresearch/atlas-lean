/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.StableSparseCentres
public import MathlibExt.GraphTheory.RamseyInducedSizes.CommonDeletion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# One deletion preserving many successful separated centres

The discrepancy between the perturbed and unperturbed walks is charged to the absolute centered
sampling errors of the individual steps. Only the sum of those errors must be small.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Let the centres `p i` at a family `I` of at least 1010 times in `[0,t]` be separated by
`u > 0`. Each time succeeds on at least a quarter of `m`-deletions of `U`. If each actual step
of `q D` loses at most the absolute centered sum of weights bounded by one and
`24000 t √m ≤ |I|u`, then one deletion succeeds on at least `|I|/400` indices whose actual
centres are separated by `u/100`. Requires `0 < m < |U|`. -/
public theorem sampled_separated_centres {V : Type*} (U : Finset V) (t : ℕ) (I : Finset ℕ)
    (p : ℕ → ℝ) (q : Finset V → ℕ → ℝ) (w : ℕ → V → ℝ) (ok : Finset V → ℕ → Prop)
    [DecidableRel ok] {m : ℕ} (hm : 0 < m) (hmU : m < U.card) {u : ℝ} (hu : 0 < u)
    (hI : I ⊆ range (t + 1)) (hsize : 1010 ≤ I.card) (hcost : 24000 * t * Real.sqrt m ≤ I.card * u)
    (hw : ∀ i < t, ∀ v ∈ U, |w i v| ≤ 1) (hsep : ∀ i ∈ I, ∀ j ∈ I, i < j → p i + u ≤ p j)
    (hgood : ∀ i ∈ I, (U.powersetCard m).card ≤ 4 * ((U.powersetCard m).filter (ok · i)).card)
    (hstep : ∀ D ∈ U.powersetCard m, ∀ i < t, p (i + 1) - p i -
      |(∑ v ∈ D, w i v) - (m : ℝ) / U.card * ∑ v ∈ U, w i v| ≤ q D (i + 1) - q D i) :
    ∃ D ∈ U.powersetCard m, ∃ J ⊆ I, I.card ≤ 400 * J.card ∧ (∀ i ∈ J, ok D i) ∧
      ∀ i ∈ J, ∀ j ∈ J, i < j → q D i + u / 100 ≤ q D j := by
  classical
  obtain ⟨D,hD,hj,herr⟩ := exists_common_deletion U (range t) I w ok zero_lt_one hm hmU
    (fun i hi => hw i (mem_range.mp hi)) hgood
  let S := I.filter (ok D)
  let err i := |(∑ v ∈ D, w i v) - (m : ℝ)/U.card * ∑ v ∈ U, w i v|
  let E i := ∑ x ∈ range i, err x
  have hE : Monotone E := monotone_nat_of_le_succ fun i => by
    dsimp only [E]
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hS : 101 ≤ S.card := by change I.card ≤ 10*S.card at hj; omega
  have h₁ : (I.card : ℝ) ≤ 10 * S.card := by exact_mod_cast hj
  have h₂ : (101 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hpay : E t ≤ ((S.card : ℝ)-1)*u/100 := by
    simp only [card_range,mul_one] at herr
    change E t ≤ _ at herr
    linarith only [herr,hcost,hu,mul_le_mul_of_nonneg_right h₁ hu.le,
      mul_le_mul_of_nonneg_right h₂ hu.le]
  have hm' (i j : ℕ) (hij : i ≤ j) (ht : j ≤ t) : q D i - p i + E i ≤ q D j - p j + E j := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      apply (ih (by omega)).trans
      have hh : E (j+1) = E j + err j := sum_range_succ ..
      have hs := hstep D hD j (by omega)
      change p (j+1) - p j - err j ≤ _ at hs
      linarith only [hh,hs]
  have hsub : S ⊆ I := filter_subset ..
  have htS (i : ℕ) (hi : i ∈ S) := Nat.le_of_lt_succ (mem_range.mp (hI (hsub hi)))
  obtain ⟨J,hJ,hJc,hJg⟩ := stable_sparse_centres S p (q D) E t hS hu htS hE (by simp [E]) hpay
    (fun i hi j hj => hsep i (hsub hi) j (hsub hj)) (fun i _ j hj hij => by
      linarith only [hm' i j hij.le (htS j hj)])
  change I.card ≤ 10*S.card at hj
  exact ⟨D,hD,J,hJ.trans hsub,by omega,fun i hi => (mem_filter.mp (hJ hi)).2,hJg⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
