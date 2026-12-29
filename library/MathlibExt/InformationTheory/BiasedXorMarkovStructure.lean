/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.InformationTheory.MutualInformation
public import MathlibExt.Probability.ProbabilityMassFunction.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

private def det (t : Bool → Bool → ℝ) := t false false * t true true - t false true * t true false

private lemma zero_iff (t : Bool → Bool → ℝ) (h : (∑ i, ∑ j, t i j) = 1) :
    det t = 0 ↔ ∀ i j, t i j = (∑ k, t i k)*(∑ k, t k j) := by
  simp only [Fintype.sum_bool] at h ⊢
  constructor
  · intro d i j; unfold det at d
    have e : t i j * (t true true + t true false + (t false true + t false false)) = t i j := by
      rw [h,mul_one]
    cases i <;> cases j <;> nlinarith only [e,d]
  · intro f; have h₀ := f false false
    have e := congrArg (fun s => t false false * s) h
    unfold det; nlinarith only [h₀,e]

private lemma toReal_sum_pmf {α : Type*} [Fintype α] (Q : PMF α) : (∑ a, (Q a).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top Q a)]
  have h := PMF.tsum_coe Q
  rw [tsum_fintype] at h
  simp [h]

-- Independence of a law on pairs of bits is the vanishing of the determinant of its masses.
private lemma indep_iff_det (Q : PMF (Bool × Bool)) :
    Q = prodJoint (Q.map Prod.fst) (Q.map Prod.snd) ↔ det (fun u v => (Q (u, v)).toReal) = 0 := by
  have hs : (∑ i, ∑ j, (fun u v => (Q (u, v)).toReal) i j) = 1 := by
    rw [← Fintype.sum_prod_type' (fun u v => (Q (u, v)).toReal)]
    exact toReal_sum_pmf Q
  rw [zero_iff _ hs]
  have key : ∀ i j, (prodJoint (Q.map Prod.fst) (Q.map Prod.snd) (i, j)).toReal =
      (∑ k, (Q (i, k)).toReal) * (∑ k, (Q (k, j)).toReal) := by
    intro i j
    rw [prodJoint_apply, PMF.map_fst_apply, PMF.map_snd_apply, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  constructor
  · intro h i j
    rw [← key]
    exact congrArg (fun R : PMF (Bool × Bool) => (R (i, j)).toReal) h
  · intro h
    ext ⟨i, j⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), key]
    exact h i j

private lemma toReal_map {α β : Type*} [Fintype α] [DecidableEq β] (P : PMF α) (g : α → β) (b : β) :
    ((P.map g) b).toReal = ∑ a, if b = g a then (P a).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  · intro a _
    split_ifs <;> simp [PMF.apply_ne_top]

private lemma toReal_filter {α : Type*} [Fintype α] (P : PMF α) (s : Set α)
    (h : ∃ a ∈ s, a ∈ P.support) (a : α) :
    ((P.filter s h) a).toReal =
      s.indicator (fun a => (P a).toReal) a * (∑ a', s.indicator (fun a => (P a).toReal) a')⁻¹ := by
  classical
  have ind : ∀ x, (s.indicator (⇑P) x).toReal = s.indicator (fun a => (P a).toReal) x := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [PMF.filter_apply, tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sum, ind]
  · simp_rw [ind]
  · intro x _
    by_cases hx : x ∈ s <;> simp [hx, PMF.apply_ne_top]

/-- **Independence and conditioning in a biased XOR triangle.**
Given two biases $a, b$ with $0 < a < 1$ and $0 < b < 1$, the theorem constructs the law $P$ of
a triple of bits $(X, Z, Y)$ in which $X$ and $Z$ are independent, $X$ is true with probability
$a$, $Z$ is true with probability $b$, and $Y = X \oplus Z$. Call a law on pairs of bits
independent if it is the product of its two marginals. Then: the law of $(X, Z)$ is independent;
the law of $(X, Y)$ is independent exactly when $b = 1/2$; the law of $(Z, Y)$ is independent
exactly when $a = 1/2$. Moreover, for each value $i$ of each of the three bits, the event that
this bit equals $i$ has positive probability, and the conditional law of the other two bits
given that event is not independent.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.27(a), (I.7)–(I.8), pp. 179–180, asks about graphical models
for one biased XOR law. The pairwise independence thresholds and the conditional dependence
classification for two arbitrary interior biases are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem biased_xor_markov_structure (a b : ℝ) (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    let bern := fun (p : ℝ) (i : Bool) => if i then p else 1 - p
    let weight := fun w : Bool × Bool × Bool =>
      if w.2.2 = (w.1 ^^ w.2.1) then bern a w.1 * bern b w.2.1 else 0
    let P : PMF (Bool × Bool × Bool) := PMF.ofFintype (fun w => ENNReal.ofReal (weight w)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => by
        dsimp only [weight, bern]
        split_ifs <;> nlinarith [ha.1, ha.2, hb.1, hb.2])]
      simp [weight, bern, Fintype.sum_prod_type]
      ring_nf)
    let independent := fun Q : PMF (Bool × Bool) => Q = prodJoint (Q.map Prod.fst) (Q.map Prod.snd)
    independent (P.map fun w => (w.1, w.2.1)) ∧
      (independent (P.map fun w => (w.1, w.2.2)) ↔ b = 1/2) ∧
      (independent (P.map fun w => (w.2.1, w.2.2)) ↔ a = 1/2) ∧
      ∀ i : Bool,
        (∃ h, ¬ independent ((P.filter {w | w.1 = i} h).map fun w => (w.2.1, w.2.2))) ∧
        (∃ h, ¬ independent ((P.filter {w | w.2.1 = i} h).map fun w => (w.1, w.2.2))) ∧
        (∃ h, ¬ independent ((P.filter {w | w.2.2 = i} h).map fun w => (w.1, w.2.1))) := by
  intro bern weight P independent
  have pa : 0 < 1 - a := sub_pos.mpr ha.2
  have pb : 0 < 1 - b := sub_pos.mpr hb.2
  have wnn : ∀ w, 0 ≤ weight w := fun w => by
    dsimp only [weight, bern]
    split_ifs <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have Pw : ∀ w, (P w).toReal = weight w := fun w => by
    simp only [P, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (wnn w)
  have ab := mul_pos ha.1 hb.1
  have apb := mul_pos ha.1 pb
  have pab := mul_pos pa hb.1
  have papb := mul_pos pa pb
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · simp only [independent, indep_iff_det, toReal_map, Pw]
    simp [det, weight, bern, Fintype.sum_prod_type]
    ring
  · simp only [independent, indep_iff_det, toReal_map, Pw]
    suffices h : (1 - a) * (1 - b) * (a * (1 - b)) - (1 - a) * b * (a * b) = 0 ↔ b = 2⁻¹ by
      simpa [det, weight, bern, Fintype.sum_prod_type] using h
    rw [show (1 - a) * (1 - b) * (a * (1 - b)) - (1 - a) * b * (a * b) =
      a * (1 - a) * (1 - 2 * b) by ring, mul_eq_zero, or_iff_right (mul_pos ha.1 pa).ne']
    constructor <;> intro h <;> linarith
  · simp only [independent, indep_iff_det, toReal_map, Pw]
    suffices h : (1 - a) * (1 - b) * ((1 - a) * b) - a * (1 - b) * (a * b) = 0 ↔ a = 2⁻¹ by
      simpa [det, weight, bern, Fintype.sum_prod_type] using h
    rw [show (1 - a) * (1 - b) * ((1 - a) * b) - a * (1 - b) * (a * b) =
      b * (1 - b) * (1 - 2 * a) by ring, mul_eq_zero, or_iff_right (mul_pos hb.1 pb).ne']
    constructor <;> intro h <;> linarith
  · cases i
    · refine ⟨⟨⟨(false, false, false), by simp, by simpa [P, weight, bern] using papb⟩, ?_⟩,
        ⟨⟨(false, false, false), by simp, by simpa [P, weight, bern] using papb⟩, ?_⟩,
        ⟨⟨(false, false, false), by simp, by simpa [P, weight, bern] using papb⟩, ?_⟩⟩ <;>
      · simp only [independent, indep_iff_det, toReal_map, toReal_filter, Pw]
        simp [det, weight, bern, Fintype.sum_prod_type, Set.indicator]
        field_simp
        and_intros <;> intro h <;> nlinarith
    · refine ⟨⟨⟨(true, false, true), by simp, by simpa [P, weight, bern] using apb⟩, ?_⟩,
        ⟨⟨(false, true, true), by simp, by simpa [P, weight, bern] using pab⟩, ?_⟩,
        ⟨⟨(true, false, true), by simp, by simpa [P, weight, bern] using apb⟩, ?_⟩⟩ <;>
      · simp only [independent, indep_iff_det, toReal_map, toReal_filter, Pw]
        simp [det, weight, bern, Fintype.sum_prod_type, Set.indicator]
        field_simp
        and_intros <;> intro h <;> nlinarith

end InformationTheory
